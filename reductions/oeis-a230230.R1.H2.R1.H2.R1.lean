import OMAReductions.R_oeis_a230230_R1_H2_R1
import Mathlib

/-
  Every n with 1153 < n ≤ 1303 satisfies the leftover claim of oeis-a230230.R1.H2.R1, by explicit witnesses.
  The witnesses come from the same search used for the parent split (1003 < n ≤ 1153).
  The leftover is every n > 1303.
-/

namespace OMA.R_oeis_a230230_R1_H2_R1_H2_R1

private theorem exists_1154 : ∃ p q : ℕ, p + q = 2 * 1154 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨431, 1877, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1155 : ∃ p q : ℕ, p + q = 2 * 1155 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨23, 2287, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1156 : ∃ p q : ℕ, p + q = 2 * 1156 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨61, 2251, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1157 : ∃ p q : ℕ, p + q = 2 * 1157 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨41, 2273, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1158 : ∃ p q : ℕ, p + q = 2 * 1158 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨137, 2179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1159 : ∃ p q : ℕ, p + q = 2 * 1159 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨31, 2287, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1160 : ∃ p q : ℕ, p + q = 2 * 1160 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨47, 2273, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1161 : ∃ p q : ℕ, p + q = 2 * 1161 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨101, 2221, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1162 : ∃ p q : ℕ, p + q = 2 * 1162 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨37, 2287, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1163 : ∃ p q : ℕ, p + q = 2 * 1163 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨53, 2273, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1164 : ∃ p q : ℕ, p + q = 2 * 1164 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨41, 2287, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1165 : ∃ p q : ℕ, p + q = 2 * 1165 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨79, 2251, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1166 : ∃ p q : ℕ, p + q = 2 * 1166 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨59, 2273, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1167 : ∃ p q : ℕ, p + q = 2 * 1167 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨47, 2287, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1168 : ∃ p q : ℕ, p + q = 2 * 1168 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨157, 2179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1169 : ∃ p q : ℕ, p + q = 2 * 1169 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨251, 2087, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1170 : ∃ p q : ℕ, p + q = 2 * 1170 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨53, 2287, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1171 : ∃ p q : ℕ, p + q = 2 * 1171 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨163, 2179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1172 : ∃ p q : ℕ, p + q = 2 * 1172 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨5, 2339, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1173 : ∃ p q : ℕ, p + q = 2 * 1173 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨7, 2339, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1174 : ∃ p q : ℕ, p + q = 2 * 1174 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨61, 2287, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1175 : ∃ p q : ℕ, p + q = 2 * 1175 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨11, 2339, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1176 : ∃ p q : ℕ, p + q = 2 * 1176 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨13, 2339, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1177 : ∃ p q : ℕ, p + q = 2 * 1177 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨67, 2287, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1178 : ∃ p q : ℕ, p + q = 2 * 1178 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨17, 2339, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1179 : ∃ p q : ℕ, p + q = 2 * 1179 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨19, 2339, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1180 : ∃ p q : ℕ, p + q = 2 * 1180 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨109, 2251, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1181 : ∃ p q : ℕ, p + q = 2 * 1181 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨23, 2339, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1182 : ∃ p q : ℕ, p + q = 2 * 1182 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨277, 2087, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1183 : ∃ p q : ℕ, p + q = 2 * 1183 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨79, 2287, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1184 : ∃ p q : ℕ, p + q = 2 * 1184 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨257, 2111, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1185 : ∃ p q : ℕ, p + q = 2 * 1185 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨31, 2339, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1186 : ∃ p q : ℕ, p + q = 2 * 1186 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨151, 2221, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1187 : ∃ p q : ℕ, p + q = 2 * 1187 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨101, 2273, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1188 : ∃ p q : ℕ, p + q = 2 * 1188 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨37, 2339, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1189 : ∃ p q : ℕ, p + q = 2 * 1189 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨157, 2221, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1190 : ∃ p q : ℕ, p + q = 2 * 1190 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨41, 2339, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1191 : ∃ p q : ℕ, p + q = 2 * 1191 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨109, 2273, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1192 : ∃ p q : ℕ, p + q = 2 * 1192 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨97, 2287, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1193 : ∃ p q : ℕ, p + q = 2 * 1193 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨47, 2339, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1194 : ∃ p q : ℕ, p + q = 2 * 1194 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨5, 2383, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1195 : ∃ p q : ℕ, p + q = 2 * 1195 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨7, 2383, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1196 : ∃ p q : ℕ, p + q = 2 * 1196 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨53, 2339, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1197 : ∃ p q : ℕ, p + q = 2 * 1197 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨5, 2389, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1198 : ∃ p q : ℕ, p + q = 2 * 1198 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨7, 2389, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1199 : ∃ p q : ℕ, p + q = 2 * 1199 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨59, 2339, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1200 : ∃ p q : ℕ, p + q = 2 * 1200 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨11, 2389, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1201 : ∃ p q : ℕ, p + q = 2 * 1201 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨13, 2389, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1202 : ∃ p q : ℕ, p + q = 2 * 1202 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨5, 2399, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1203 : ∃ p q : ℕ, p + q = 2 * 1203 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨7, 2399, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1204 : ∃ p q : ℕ, p + q = 2 * 1204 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨19, 2389, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1205 : ∃ p q : ℕ, p + q = 2 * 1205 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨11, 2399, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1206 : ∃ p q : ℕ, p + q = 2 * 1206 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨13, 2399, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1207 : ∃ p q : ℕ, p + q = 2 * 1207 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨31, 2383, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1208 : ∃ p q : ℕ, p + q = 2 * 1208 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨5, 2411, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1209 : ∃ p q : ℕ, p + q = 2 * 1209 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨7, 2411, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1210 : ∃ p q : ℕ, p + q = 2 * 1210 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨31, 2389, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1211 : ∃ p q : ℕ, p + q = 2 * 1211 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨11, 2411, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1212 : ∃ p q : ℕ, p + q = 2 * 1212 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨13, 2411, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1213 : ∃ p q : ℕ, p + q = 2 * 1213 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨37, 2389, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1214 : ∃ p q : ℕ, p + q = 2 * 1214 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨17, 2411, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1215 : ∃ p q : ℕ, p + q = 2 * 1215 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨19, 2411, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1216 : ∃ p q : ℕ, p + q = 2 * 1216 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨229, 2203, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1217 : ∃ p q : ℕ, p + q = 2 * 1217 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨23, 2411, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1218 : ∃ p q : ℕ, p + q = 2 * 1218 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨37, 2399, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1219 : ∃ p q : ℕ, p + q = 2 * 1219 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨151, 2287, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1220 : ∃ p q : ℕ, p + q = 2 * 1220 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨41, 2399, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1221 : ∃ p q : ℕ, p + q = 2 * 1221 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨5, 2437, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1222 : ∃ p q : ℕ, p + q = 2 * 1222 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨7, 2437, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1223 : ∃ p q : ℕ, p + q = 2 * 1223 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨5, 2441, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1224 : ∃ p q : ℕ, p + q = 2 * 1224 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨7, 2441, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1225 : ∃ p q : ℕ, p + q = 2 * 1225 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨13, 2437, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1226 : ∃ p q : ℕ, p + q = 2 * 1226 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨5, 2447, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1227 : ∃ p q : ℕ, p + q = 2 * 1227 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨7, 2447, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1228 : ∃ p q : ℕ, p + q = 2 * 1228 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨19, 2437, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1229 : ∃ p q : ℕ, p + q = 2 * 1229 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨11, 2447, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1230 : ∃ p q : ℕ, p + q = 2 * 1230 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨13, 2447, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1231 : ∃ p q : ℕ, p + q = 2 * 1231 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨79, 2383, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1232 : ∃ p q : ℕ, p + q = 2 * 1232 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨17, 2447, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1233 : ∃ p q : ℕ, p + q = 2 * 1233 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨19, 2447, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1234 : ∃ p q : ℕ, p + q = 2 * 1234 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨31, 2437, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1235 : ∃ p q : ℕ, p + q = 2 * 1235 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨23, 2447, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1236 : ∃ p q : ℕ, p + q = 2 * 1236 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨5, 2467, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1237 : ∃ p q : ℕ, p + q = 2 * 1237 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨7, 2467, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1238 : ∃ p q : ℕ, p + q = 2 * 1238 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨137, 2339, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1239 : ∃ p q : ℕ, p + q = 2 * 1239 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨11, 2467, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1240 : ∃ p q : ℕ, p + q = 2 * 1240 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨13, 2467, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1241 : ∃ p q : ℕ, p + q = 2 * 1241 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨41, 2441, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1242 : ∃ p q : ℕ, p + q = 2 * 1242 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨17, 2467, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1243 : ∃ p q : ℕ, p + q = 2 * 1243 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨19, 2467, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1244 : ∃ p q : ℕ, p + q = 2 * 1244 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨41, 2447, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1245 : ∃ p q : ℕ, p + q = 2 * 1245 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨23, 2467, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1246 : ∃ p q : ℕ, p + q = 2 * 1246 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨109, 2383, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1247 : ∃ p q : ℕ, p + q = 2 * 1247 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨47, 2447, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1248 : ∃ p q : ℕ, p + q = 2 * 1248 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨59, 2437, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1249 : ∃ p q : ℕ, p + q = 2 * 1249 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨31, 2467, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1250 : ∃ p q : ℕ, p + q = 2 * 1250 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨53, 2447, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1251 : ∃ p q : ℕ, p + q = 2 * 1251 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨61, 2441, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1252 : ∃ p q : ℕ, p + q = 2 * 1252 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨37, 2467, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1253 : ∃ p q : ℕ, p + q = 2 * 1253 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨59, 2447, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1254 : ∃ p q : ℕ, p + q = 2 * 1254 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨41, 2467, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1255 : ∃ p q : ℕ, p + q = 2 * 1255 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨223, 2287, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1256 : ∃ p q : ℕ, p + q = 2 * 1256 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨101, 2411, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1257 : ∃ p q : ℕ, p + q = 2 * 1257 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨47, 2467, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1258 : ∃ p q : ℕ, p + q = 2 * 1258 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨79, 2437, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1259 : ∃ p q : ℕ, p + q = 2 * 1259 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨107, 2411, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1260 : ∃ p q : ℕ, p + q = 2 * 1260 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨53, 2467, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1261 : ∃ p q : ℕ, p + q = 2 * 1261 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨433, 2089, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1262 : ∃ p q : ℕ, p + q = 2 * 1262 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨83, 2441, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1263 : ∃ p q : ℕ, p + q = 2 * 1263 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨5, 2521, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1264 : ∃ p q : ℕ, p + q = 2 * 1264 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨7, 2521, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1265 : ∃ p q : ℕ, p + q = 2 * 1265 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨83, 2447, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1266 : ∃ p q : ℕ, p + q = 2 * 1266 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨11, 2521, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1267 : ∃ p q : ℕ, p + q = 2 * 1267 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨13, 2521, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1268 : ∃ p q : ℕ, p + q = 2 * 1268 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨5, 2531, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1269 : ∃ p q : ℕ, p + q = 2 * 1269 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨7, 2531, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1270 : ∃ p q : ℕ, p + q = 2 * 1270 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨19, 2521, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1271 : ∃ p q : ℕ, p + q = 2 * 1271 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨11, 2531, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1272 : ∃ p q : ℕ, p + q = 2 * 1272 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨13, 2531, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1273 : ∃ p q : ℕ, p + q = 2 * 1273 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨79, 2467, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1274 : ∃ p q : ℕ, p + q = 2 * 1274 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨5, 2543, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1275 : ∃ p q : ℕ, p + q = 2 * 1275 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨7, 2543, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1276 : ∃ p q : ℕ, p + q = 2 * 1276 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨31, 2521, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1277 : ∃ p q : ℕ, p + q = 2 * 1277 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨11, 2543, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1278 : ∃ p q : ℕ, p + q = 2 * 1278 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨13, 2543, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1279 : ∃ p q : ℕ, p + q = 2 * 1279 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨37, 2521, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1280 : ∃ p q : ℕ, p + q = 2 * 1280 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨17, 2543, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1281 : ∃ p q : ℕ, p + q = 2 * 1281 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨5, 2557, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1282 : ∃ p q : ℕ, p + q = 2 * 1282 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨7, 2557, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1283 : ∃ p q : ℕ, p + q = 2 * 1283 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨23, 2543, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1284 : ∃ p q : ℕ, p + q = 2 * 1284 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨11, 2557, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1285 : ∃ p q : ℕ, p + q = 2 * 1285 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨13, 2557, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1286 : ∃ p q : ℕ, p + q = 2 * 1286 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨41, 2531, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1287 : ∃ p q : ℕ, p + q = 2 * 1287 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨17, 2557, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1288 : ∃ p q : ℕ, p + q = 2 * 1288 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨19, 2557, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1289 : ∃ p q : ℕ, p + q = 2 * 1289 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨47, 2531, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1290 : ∃ p q : ℕ, p + q = 2 * 1290 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨23, 2557, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1291 : ∃ p q : ℕ, p + q = 2 * 1291 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨61, 2521, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1292 : ∃ p q : ℕ, p + q = 2 * 1292 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨41, 2543, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1293 : ∃ p q : ℕ, p + q = 2 * 1293 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨313, 2273, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1294 : ∃ p q : ℕ, p + q = 2 * 1294 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨31, 2557, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1295 : ∃ p q : ℕ, p + q = 2 * 1295 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨47, 2543, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1296 : ∃ p q : ℕ, p + q = 2 * 1296 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨61, 2531, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1297 : ∃ p q : ℕ, p + q = 2 * 1297 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨37, 2557, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1298 : ∃ p q : ℕ, p + q = 2 * 1298 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨53, 2543, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1299 : ∃ p q : ℕ, p + q = 2 * 1299 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨5, 2593, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1300 : ∃ p q : ℕ, p + q = 2 * 1300 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨7, 2593, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1301 : ∃ p q : ℕ, p + q = 2 * 1301 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨59, 2543, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1302 : ∃ p q : ℕ, p + q = 2 * 1302 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨11, 2593, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1303 : ∃ p q : ℕ, p + q = 2 * 1303 ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) :=
  ⟨13, 2593, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_1154_1173 (n : ℕ) (hlo : 1154 ≤ n) (hhi : n ≤ 1173) :
    ∃ p q : ℕ, p + q = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) := by
  interval_cases n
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
  · exact exists_1171
  · exact exists_1172
  · exact exists_1173
private theorem exists_block_1174_1193 (n : ℕ) (hlo : 1174 ≤ n) (hhi : n ≤ 1193) :
    ∃ p q : ℕ, p + q = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) := by
  interval_cases n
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
  · exact exists_1192
  · exact exists_1193
private theorem exists_block_1194_1213 (n : ℕ) (hlo : 1194 ≤ n) (hhi : n ≤ 1213) :
    ∃ p q : ℕ, p + q = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) := by
  interval_cases n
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
  · exact exists_1212
  · exact exists_1213
private theorem exists_block_1214_1233 (n : ℕ) (hlo : 1214 ≤ n) (hhi : n ≤ 1233) :
    ∃ p q : ℕ, p + q = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) := by
  interval_cases n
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
  · exact exists_1232
  · exact exists_1233
private theorem exists_block_1234_1253 (n : ℕ) (hlo : 1234 ≤ n) (hhi : n ≤ 1253) :
    ∃ p q : ℕ, p + q = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) := by
  interval_cases n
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
  · exact exists_1252
  · exact exists_1253
private theorem exists_block_1254_1273 (n : ℕ) (hlo : 1254 ≤ n) (hhi : n ≤ 1273) :
    ∃ p q : ℕ, p + q = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) := by
  interval_cases n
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
  · exact exists_1272
  · exact exists_1273
private theorem exists_block_1274_1293 (n : ℕ) (hlo : 1274 ≤ n) (hhi : n ≤ 1293) :
    ∃ p q : ℕ, p + q = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) := by
  interval_cases n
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
  · exact exists_1292
  · exact exists_1293
private theorem exists_block_1294_1303 (n : ℕ) (hlo : 1294 ≤ n) (hhi : n ≤ 1303) :
    ∃ p q : ℕ, p + q = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) := by
  interval_cases n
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

private theorem exists_of_range (n : ℕ) (hn : 1153 < n) (hN : n ≤ 1303) :
    ∃ p q : ℕ, p + q = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10) := by
  rcases Nat.lt_or_ge n 1174 with h1174 | h1174
  · exact exists_block_1154_1173 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h1174)
  rcases Nat.lt_or_ge n 1194 with h1194 | h1194
  · exact exists_block_1174_1193 n h1174 (Nat.lt_succ_iff.mp h1194)
  rcases Nat.lt_or_ge n 1214 with h1214 | h1214
  · exact exists_block_1194_1213 n h1194 (Nat.lt_succ_iff.mp h1214)
  rcases Nat.lt_or_ge n 1234 with h1234 | h1234
  · exact exists_block_1214_1233 n h1214 (Nat.lt_succ_iff.mp h1234)
  rcases Nat.lt_or_ge n 1254 with h1254 | h1254
  · exact exists_block_1234_1253 n h1234 (Nat.lt_succ_iff.mp h1254)
  rcases Nat.lt_or_ge n 1274 with h1274 | h1274
  · exact exists_block_1254_1273 n h1254 (Nat.lt_succ_iff.mp h1274)
  rcases Nat.lt_or_ge n 1294 with h1294 | h1294
  · exact exists_block_1274_1293 n h1274 (Nat.lt_succ_iff.mp h1294)
  exact exists_block_1294_1303 n h1294 hN

def H1 : Prop :=
  ∀ n : ℕ, 1153 < n → n ≤ 1303 → ∃ p q : ℕ, p + q = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10)

def H2 : Prop :=
  ∀ n : ℕ, 1303 < n → 3 < n → ∃ p q : ℕ, p + q = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10)

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a230230_R1_H2_R1.H2 := by
  intro h1 h2 n hl hx0
  rcases Nat.lt_or_ge 1303 n with h | h
  · exact h2 n h hx0
  · exact h1 n hl h

end OMA.R_oeis_a230230_R1_H2_R1_H2_R1
