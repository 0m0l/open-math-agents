import OMAReductions.R_oeis_a196660_R1_H2_R2_H1_R1_H2_R1
import Mathlib

/-
  Explicit prime witnesses for odd n with 1172 ≤ n ≤ 1471 of H2 of oeis-a196660.R1.H2.R2.H1.R1.H2.R1.
  The leftover is the same statement for odd n > 1471.
-/

namespace OMA.R_oeis_a196660_R1_H2_R2_H1_R1_H2_R1_H2_R1

private lemma pow_bits (p a n : ℕ) :
    ((n.bits.foldr (fun b v => (if b then v * v * a else v * v) % p) 1 : ℕ) : ZMod p) = (a : ZMod p) ^ n := by
  induction n using Nat.binaryRec' with
  | zero => simp
  | bit b n hb ih =>
    rw [Nat.bits_append_bit n b hb, List.foldr_cons, ZMod.natCast_mod]
    cases b <;> simp [Nat.bit_val, Nat.cast_mul, ih, two_mul, pow_add]

private lemma lucas_prime (p a : ℕ) (factors : List ℕ) (h1 : 1 < p) (hf : factors.prod = p - 1)
    (hp : ∀ q ∈ factors, q.Prime)
    (hc : let v (n : ℕ) := n.bits.foldr (fun b t => (if b then t * t * a else t * t) % p) 1
      v (p - 1) = 1 ∧ factors.all (fun q => decide (v ((p - 1) / q) ≠ 1)) = true) : p.Prime := by
  let v (n : ℕ) := n.bits.foldr (fun b t => (if b then t * t * a else t * t) % p) 1
  change v (p - 1) = 1 ∧ factors.all (fun q => decide (v ((p - 1) / q) ≠ 1)) = true at hc
  have hpow (n : ℕ) : (v n : ZMod p) = (a : ZMod p) ^ n := pow_bits p a n
  have hlt (n : ℕ) : v n < p := by
    cases hb : n.bits with
    | nil => dsimp only [v]; rw [hb]; exact h1
    | cons b bs =>
      dsimp only [v]; rw [hb, List.foldr_cons]
      exact Nat.mod_lt _ (by omega)
  apply lucas_primality p (a : ZMod p)
  · rw [← hpow, hc.1, Nat.cast_one]
  · intro q hq hd
    have hmem : q ∈ factors := mem_list_primes_of_dvd_prod (Nat.prime_iff.mp hq)
      (fun b hb => Nat.prime_iff.mp (hp b hb)) (hf ▸ hd)
    have hv : v ((p - 1) / q) ≠ 1 := of_decide_eq_true (List.all_eq_true.mp hc.2 q hmem)
    rw [← hpow]
    intro heq
    haveI : Fact (1 < p) := ⟨h1⟩
    have := congr_arg ZMod.val heq
    rw [ZMod.val_natCast_of_lt (hlt _), ZMod.val_one] at this
    exact hv this

private theorem exists_1172 (ho : Odd 1172) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1172) ∣ p + 1 ∧ p < 1172 * 1172 :=
  absurd ho (by decide)
private theorem exists_1173 (ho : Odd 1173) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1173) ∣ p + 1 ∧ p < 1173 * 1173 :=
  ⟨4691, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1174 (ho : Odd 1174) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1174) ∣ p + 1 ∧ p < 1174 * 1174 :=
  absurd ho (by decide)
private theorem exists_1175 (ho : Odd 1175) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1175) ∣ p + 1 ∧ p < 1175 * 1175 :=
  ⟨21149, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1176 (ho : Odd 1176) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1176) ∣ p + 1 ∧ p < 1176 * 1176 :=
  absurd ho (by decide)
private theorem exists_1177 (ho : Odd 1177) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1177) ∣ p + 1 ∧ p < 1177 * 1177 :=
  ⟨16477, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1178 (ho : Odd 1178) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1178) ∣ p + 1 ∧ p < 1178 * 1178 :=
  absurd ho (by decide)
private theorem exists_1179 (ho : Odd 1179) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1179) ∣ p + 1 ∧ p < 1179 * 1179 :=
  ⟨2357, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1180 (ho : Odd 1180) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1180) ∣ p + 1 ∧ p < 1180 * 1180 :=
  absurd ho (by decide)
private theorem exists_1181 (ho : Odd 1181) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1181) ∣ p + 1 ∧ p < 1181 * 1181 :=
  ⟨4723, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1182 (ho : Odd 1182) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1182) ∣ p + 1 ∧ p < 1182 * 1182 :=
  absurd ho (by decide)
private theorem exists_1183 (ho : Odd 1183) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1183) ∣ p + 1 ∧ p < 1183 * 1183 :=
  ⟨9463, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1184 (ho : Odd 1184) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1184) ∣ p + 1 ∧ p < 1184 * 1184 :=
  absurd ho (by decide)
private theorem exists_1185 (ho : Odd 1185) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1185) ∣ p + 1 ∧ p < 1185 * 1185 :=
  ⟨7109, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1186 (ho : Odd 1186) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1186) ∣ p + 1 ∧ p < 1186 * 1186 :=
  absurd ho (by decide)
private theorem exists_1187 (ho : Odd 1187) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1187) ∣ p + 1 ∧ p < 1187 * 1187 :=
  ⟨7121, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1188 (ho : Odd 1188) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1188) ∣ p + 1 ∧ p < 1188 * 1188 :=
  absurd ho (by decide)
private theorem exists_1189 (ho : Odd 1189) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1189) ∣ p + 1 ∧ p < 1189 * 1189 :=
  ⟨2377, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1190 (ho : Odd 1190) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1190) ∣ p + 1 ∧ p < 1190 * 1190 :=
  absurd ho (by decide)
private theorem exists_1191 (ho : Odd 1191) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1191) ∣ p + 1 ∧ p < 1191 * 1191 :=
  ⟨2381, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1192 (ho : Odd 1192) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1192) ∣ p + 1 ∧ p < 1192 * 1192 :=
  absurd ho (by decide)
private theorem exists_1193 (ho : Odd 1193) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1193) ∣ p + 1 ∧ p < 1193 * 1193 :=
  ⟨19087, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1194 (ho : Odd 1194) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1194) ∣ p + 1 ∧ p < 1194 * 1194 :=
  absurd ho (by decide)
private theorem exists_1195 (ho : Odd 1195) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1195) ∣ p + 1 ∧ p < 1195 * 1195 :=
  ⟨2389, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1196 (ho : Odd 1196) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1196) ∣ p + 1 ∧ p < 1196 * 1196 :=
  absurd ho (by decide)
private theorem exists_1197 (ho : Odd 1197) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1197) ∣ p + 1 ∧ p < 1197 * 1197 :=
  ⟨2393, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1198 (ho : Odd 1198) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1198) ∣ p + 1 ∧ p < 1198 * 1198 :=
  absurd ho (by decide)
private theorem exists_1199 (ho : Odd 1199) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1199) ∣ p + 1 ∧ p < 1199 * 1199 :=
  ⟨7193, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1200 (ho : Odd 1200) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1200) ∣ p + 1 ∧ p < 1200 * 1200 :=
  absurd ho (by decide)
private theorem exists_1201 (ho : Odd 1201) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1201) ∣ p + 1 ∧ p < 1201 * 1201 :=
  ⟨14411, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1202 (ho : Odd 1202) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1202) ∣ p + 1 ∧ p < 1202 * 1202 :=
  absurd ho (by decide)
private theorem exists_1203 (ho : Odd 1203) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1203) ∣ p + 1 ∧ p < 1203 * 1203 :=
  ⟨9623, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1204 (ho : Odd 1204) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1204) ∣ p + 1 ∧ p < 1204 * 1204 :=
  absurd ho (by decide)
private theorem exists_1205 (ho : Odd 1205) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1205) ∣ p + 1 ∧ p < 1205 * 1205 :=
  ⟨7229, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1206 (ho : Odd 1206) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1206) ∣ p + 1 ∧ p < 1206 * 1206 :=
  absurd ho (by decide)
private theorem exists_1207 (ho : Odd 1207) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1207) ∣ p + 1 ∧ p < 1207 * 1207 :=
  ⟨36209, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1208 (ho : Odd 1208) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1208) ∣ p + 1 ∧ p < 1208 * 1208 :=
  absurd ho (by decide)
private theorem exists_1209 (ho : Odd 1209) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1209) ∣ p + 1 ∧ p < 1209 * 1209 :=
  ⟨2417, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1210 (ho : Odd 1210) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1210) ∣ p + 1 ∧ p < 1210 * 1210 :=
  absurd ho (by decide)
private theorem exists_1211 (ho : Odd 1211) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1211) ∣ p + 1 ∧ p < 1211 * 1211 :=
  ⟨12109, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1212 (ho : Odd 1212) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1212) ∣ p + 1 ∧ p < 1212 * 1212 :=
  absurd ho (by decide)
private theorem exists_1213 (ho : Odd 1213) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1213) ∣ p + 1 ∧ p < 1213 * 1213 :=
  ⟨16981, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1214 (ho : Odd 1214) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1214) ∣ p + 1 ∧ p < 1214 * 1214 :=
  absurd ho (by decide)
private theorem exists_1215 (ho : Odd 1215) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1215) ∣ p + 1 ∧ p < 1215 * 1215 :=
  ⟨9719, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1216 (ho : Odd 1216) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1216) ∣ p + 1 ∧ p < 1216 * 1216 :=
  absurd ho (by decide)
private theorem exists_1217 (ho : Odd 1217) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1217) ∣ p + 1 ∧ p < 1217 * 1217 :=
  ⟨19471, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1218 (ho : Odd 1218) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1218) ∣ p + 1 ∧ p < 1218 * 1218 :=
  absurd ho (by decide)
private theorem exists_1219 (ho : Odd 1219) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1219) ∣ p + 1 ∧ p < 1219 * 1219 :=
  ⟨2437, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1220 (ho : Odd 1220) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1220) ∣ p + 1 ∧ p < 1220 * 1220 :=
  absurd ho (by decide)
private theorem exists_1221 (ho : Odd 1221) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1221) ∣ p + 1 ∧ p < 1221 * 1221 :=
  ⟨2441, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1222 (ho : Odd 1222) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1222) ∣ p + 1 ∧ p < 1222 * 1222 :=
  absurd ho (by decide)
private theorem exists_1223 (ho : Odd 1223) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1223) ∣ p + 1 ∧ p < 1223 * 1223 :=
  ⟨22013, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1224 (ho : Odd 1224) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1224) ∣ p + 1 ∧ p < 1224 * 1224 :=
  absurd ho (by decide)
private theorem exists_1225 (ho : Odd 1225) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1225) ∣ p + 1 ∧ p < 1225 * 1225 :=
  ⟨7349, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1226 (ho : Odd 1226) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1226) ∣ p + 1 ∧ p < 1226 * 1226 :=
  absurd ho (by decide)
private theorem exists_1227 (ho : Odd 1227) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1227) ∣ p + 1 ∧ p < 1227 * 1227 :=
  ⟨12269, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1228 (ho : Odd 1228) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1228) ∣ p + 1 ∧ p < 1228 * 1228 :=
  absurd ho (by decide)
private theorem exists_1229 (ho : Odd 1229) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1229) ∣ p + 1 ∧ p < 1229 * 1229 :=
  ⟨12289, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1230 (ho : Odd 1230) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1230) ∣ p + 1 ∧ p < 1230 * 1230 :=
  absurd ho (by decide)
private theorem exists_1231 (ho : Odd 1231) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1231) ∣ p + 1 ∧ p < 1231 * 1231 :=
  ⟨14771, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1232 (ho : Odd 1232) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1232) ∣ p + 1 ∧ p < 1232 * 1232 :=
  absurd ho (by decide)
private theorem exists_1233 (ho : Odd 1233) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1233) ∣ p + 1 ∧ p < 1233 * 1233 :=
  ⟨4931, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1234 (ho : Odd 1234) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1234) ∣ p + 1 ∧ p < 1234 * 1234 :=
  absurd ho (by decide)
private theorem exists_1235 (ho : Odd 1235) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1235) ∣ p + 1 ∧ p < 1235 * 1235 :=
  ⟨19759, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1236 (ho : Odd 1236) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1236) ∣ p + 1 ∧ p < 1236 * 1236 :=
  absurd ho (by decide)
private theorem exists_1237 (ho : Odd 1237) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1237) ∣ p + 1 ∧ p < 1237 * 1237 :=
  ⟨2473, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1238 (ho : Odd 1238) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1238) ∣ p + 1 ∧ p < 1238 * 1238 :=
  absurd ho (by decide)
private theorem exists_1239 (ho : Odd 1239) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1239) ∣ p + 1 ∧ p < 1239 * 1239 :=
  ⟨2477, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1240 (ho : Odd 1240) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1240) ∣ p + 1 ∧ p < 1240 * 1240 :=
  absurd ho (by decide)
private theorem exists_1241 (ho : Odd 1241) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1241) ∣ p + 1 ∧ p < 1241 * 1241 :=
  ⟨12409, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1242 (ho : Odd 1242) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1242) ∣ p + 1 ∧ p < 1242 * 1242 :=
  absurd ho (by decide)
private theorem exists_1243 (ho : Odd 1243) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1243) ∣ p + 1 ∧ p < 1243 * 1243 :=
  ⟨7457, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1244 (ho : Odd 1244) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1244) ∣ p + 1 ∧ p < 1244 * 1244 :=
  absurd ho (by decide)
private theorem exists_1245 (ho : Odd 1245) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1245) ∣ p + 1 ∧ p < 1245 * 1245 :=
  ⟨14939, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1246 (ho : Odd 1246) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1246) ∣ p + 1 ∧ p < 1246 * 1246 :=
  absurd ho (by decide)
private theorem exists_1247 (ho : Odd 1247) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1247) ∣ p + 1 ∧ p < 1247 * 1247 :=
  ⟨4987, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1248 (ho : Odd 1248) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1248) ∣ p + 1 ∧ p < 1248 * 1248 :=
  absurd ho (by decide)
private theorem exists_1249 (ho : Odd 1249) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1249) ∣ p + 1 ∧ p < 1249 * 1249 :=
  ⟨22481, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1250 (ho : Odd 1250) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1250) ∣ p + 1 ∧ p < 1250 * 1250 :=
  absurd ho (by decide)
private theorem exists_1251 (ho : Odd 1251) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1251) ∣ p + 1 ∧ p < 1251 * 1251 :=
  ⟨5003, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1252 (ho : Odd 1252) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1252) ∣ p + 1 ∧ p < 1252 * 1252 :=
  absurd ho (by decide)
private theorem exists_1253 (ho : Odd 1253) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1253) ∣ p + 1 ∧ p < 1253 * 1253 :=
  ⟨5011, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1254 (ho : Odd 1254) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1254) ∣ p + 1 ∧ p < 1254 * 1254 :=
  absurd ho (by decide)
private theorem exists_1255 (ho : Odd 1255) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1255) ∣ p + 1 ∧ p < 1255 * 1255 :=
  ⟨7529, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1256 (ho : Odd 1256) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1256) ∣ p + 1 ∧ p < 1256 * 1256 :=
  absurd ho (by decide)
private theorem exists_1257 (ho : Odd 1257) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1257) ∣ p + 1 ∧ p < 1257 * 1257 :=
  ⟨7541, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1258 (ho : Odd 1258) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1258) ∣ p + 1 ∧ p < 1258 * 1258 :=
  absurd ho (by decide)
private theorem exists_1259 (ho : Odd 1259) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1259) ∣ p + 1 ∧ p < 1259 * 1259 :=
  ⟨12589, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1260 (ho : Odd 1260) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1260) ∣ p + 1 ∧ p < 1260 * 1260 :=
  absurd ho (by decide)
private theorem exists_1261 (ho : Odd 1261) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1261) ∣ p + 1 ∧ p < 1261 * 1261 :=
  ⟨2521, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1262 (ho : Odd 1262) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1262) ∣ p + 1 ∧ p < 1262 * 1262 :=
  absurd ho (by decide)
private theorem exists_1263 (ho : Odd 1263) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1263) ∣ p + 1 ∧ p < 1263 * 1263 :=
  ⟨5051, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1264 (ho : Odd 1264) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1264) ∣ p + 1 ∧ p < 1264 * 1264 :=
  absurd ho (by decide)
private theorem exists_1265 (ho : Odd 1265) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1265) ∣ p + 1 ∧ p < 1265 * 1265 :=
  ⟨5059, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1266 (ho : Odd 1266) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1266) ∣ p + 1 ∧ p < 1266 * 1266 :=
  absurd ho (by decide)
private theorem exists_1267 (ho : Odd 1267) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1267) ∣ p + 1 ∧ p < 1267 * 1267 :=
  ⟨17737, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1268 (ho : Odd 1268) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1268) ∣ p + 1 ∧ p < 1268 * 1268 :=
  absurd ho (by decide)
private theorem exists_1269 (ho : Odd 1269) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1269) ∣ p + 1 ∧ p < 1269 * 1269 :=
  ⟨10151, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1270 (ho : Odd 1270) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1270) ∣ p + 1 ∧ p < 1270 * 1270 :=
  absurd ho (by decide)
private theorem exists_1271 (ho : Odd 1271) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1271) ∣ p + 1 ∧ p < 1271 * 1271 :=
  ⟨22877, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1272 (ho : Odd 1272) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1272) ∣ p + 1 ∧ p < 1272 * 1272 :=
  absurd ho (by decide)
private theorem exists_1273 (ho : Odd 1273) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1273) ∣ p + 1 ∧ p < 1273 * 1273 :=
  ⟨38189, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1274 (ho : Odd 1274) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1274) ∣ p + 1 ∧ p < 1274 * 1274 :=
  absurd ho (by decide)
private theorem exists_1275 (ho : Odd 1275) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1275) ∣ p + 1 ∧ p < 1275 * 1275 :=
  ⟨2549, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1276 (ho : Odd 1276) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1276) ∣ p + 1 ∧ p < 1276 * 1276 :=
  absurd ho (by decide)
private theorem exists_1277 (ho : Odd 1277) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1277) ∣ p + 1 ∧ p < 1277 * 1277 :=
  ⟨5107, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1278 (ho : Odd 1278) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1278) ∣ p + 1 ∧ p < 1278 * 1278 :=
  absurd ho (by decide)
private theorem exists_1279 (ho : Odd 1279) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1279) ∣ p + 1 ∧ p < 1279 * 1279 :=
  ⟨2557, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1280 (ho : Odd 1280) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1280) ∣ p + 1 ∧ p < 1280 * 1280 :=
  absurd ho (by decide)
private theorem exists_1281 (ho : Odd 1281) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1281) ∣ p + 1 ∧ p < 1281 * 1281 :=
  ⟨10247, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1282 (ho : Odd 1282) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1282) ∣ p + 1 ∧ p < 1282 * 1282 :=
  absurd ho (by decide)
private theorem exists_1283 (ho : Odd 1283) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1283) ∣ p + 1 ∧ p < 1283 * 1283 :=
  ⟨12829, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1284 (ho : Odd 1284) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1284) ∣ p + 1 ∧ p < 1284 * 1284 :=
  absurd ho (by decide)
private theorem exists_1285 (ho : Odd 1285) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1285) ∣ p + 1 ∧ p < 1285 * 1285 :=
  ⟨17989, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1286 (ho : Odd 1286) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1286) ∣ p + 1 ∧ p < 1286 * 1286 :=
  absurd ho (by decide)
private theorem exists_1287 (ho : Odd 1287) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1287) ∣ p + 1 ∧ p < 1287 * 1287 :=
  ⟨5147, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1288 (ho : Odd 1288) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1288) ∣ p + 1 ∧ p < 1288 * 1288 :=
  absurd ho (by decide)
private theorem exists_1289 (ho : Odd 1289) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1289) ∣ p + 1 ∧ p < 1289 * 1289 :=
  ⟨12889, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1290 (ho : Odd 1290) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1290) ∣ p + 1 ∧ p < 1290 * 1290 :=
  absurd ho (by decide)
private theorem exists_1291 (ho : Odd 1291) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1291) ∣ p + 1 ∧ p < 1291 * 1291 :=
  ⟨25819, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1292 (ho : Odd 1292) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1292) ∣ p + 1 ∧ p < 1292 * 1292 :=
  absurd ho (by decide)
private theorem exists_1293 (ho : Odd 1293) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1293) ∣ p + 1 ∧ p < 1293 * 1293 :=
  ⟨5171, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1294 (ho : Odd 1294) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1294) ∣ p + 1 ∧ p < 1294 * 1294 :=
  absurd ho (by decide)
private theorem exists_1295 (ho : Odd 1295) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1295) ∣ p + 1 ∧ p < 1295 * 1295 :=
  ⟨5179, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1296 (ho : Odd 1296) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1296) ∣ p + 1 ∧ p < 1296 * 1296 :=
  absurd ho (by decide)
private theorem exists_1297 (ho : Odd 1297) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1297) ∣ p + 1 ∧ p < 1297 * 1297 :=
  ⟨2593, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1298 (ho : Odd 1298) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1298) ∣ p + 1 ∧ p < 1298 * 1298 :=
  absurd ho (by decide)
private theorem exists_1299 (ho : Odd 1299) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1299) ∣ p + 1 ∧ p < 1299 * 1299 :=
  ⟨7793, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1300 (ho : Odd 1300) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1300) ∣ p + 1 ∧ p < 1300 * 1300 :=
  absurd ho (by decide)
private theorem exists_1301 (ho : Odd 1301) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1301) ∣ p + 1 ∧ p < 1301 * 1301 :=
  ⟨13009, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1302 (ho : Odd 1302) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1302) ∣ p + 1 ∧ p < 1302 * 1302 :=
  absurd ho (by decide)
private theorem exists_1303 (ho : Odd 1303) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1303) ∣ p + 1 ∧ p < 1303 * 1303 :=
  ⟨7817, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1304 (ho : Odd 1304) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1304) ∣ p + 1 ∧ p < 1304 * 1304 :=
  absurd ho (by decide)
private theorem exists_1305 (ho : Odd 1305) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1305) ∣ p + 1 ∧ p < 1305 * 1305 :=
  ⟨2609, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1306 (ho : Odd 1306) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1306) ∣ p + 1 ∧ p < 1306 * 1306 :=
  absurd ho (by decide)
private theorem exists_1307 (ho : Odd 1307) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1307) ∣ p + 1 ∧ p < 1307 * 1307 :=
  ⟨5227, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1308 (ho : Odd 1308) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1308) ∣ p + 1 ∧ p < 1308 * 1308 :=
  absurd ho (by decide)
private theorem exists_1309 (ho : Odd 1309) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1309) ∣ p + 1 ∧ p < 1309 * 1309 :=
  ⟨2617, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1310 (ho : Odd 1310) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1310) ∣ p + 1 ∧ p < 1310 * 1310 :=
  absurd ho (by decide)
private theorem exists_1311 (ho : Odd 1311) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1311) ∣ p + 1 ∧ p < 1311 * 1311 :=
  ⟨2621, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1312 (ho : Odd 1312) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1312) ∣ p + 1 ∧ p < 1312 * 1312 :=
  absurd ho (by decide)
private theorem exists_1313 (ho : Odd 1313) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1313) ∣ p + 1 ∧ p < 1313 * 1313 :=
  ⟨7877, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1314 (ho : Odd 1314) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1314) ∣ p + 1 ∧ p < 1314 * 1314 :=
  absurd ho (by decide)
private theorem exists_1315 (ho : Odd 1315) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1315) ∣ p + 1 ∧ p < 1315 * 1315 :=
  ⟨23669, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1316 (ho : Odd 1316) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1316) ∣ p + 1 ∧ p < 1316 * 1316 :=
  absurd ho (by decide)
private theorem exists_1317 (ho : Odd 1317) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1317) ∣ p + 1 ∧ p < 1317 * 1317 :=
  ⟨2633, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1318 (ho : Odd 1318) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1318) ∣ p + 1 ∧ p < 1318 * 1318 :=
  absurd ho (by decide)
private theorem exists_1319 (ho : Odd 1319) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1319) ∣ p + 1 ∧ p < 1319 * 1319 :=
  ⟨23741, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1320 (ho : Odd 1320) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1320) ∣ p + 1 ∧ p < 1320 * 1320 :=
  absurd ho (by decide)
private theorem exists_1321 (ho : Odd 1321) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1321) ∣ p + 1 ∧ p < 1321 * 1321 :=
  ⟨10567, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1322 (ho : Odd 1322) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1322) ∣ p + 1 ∧ p < 1322 * 1322 :=
  absurd ho (by decide)
private theorem exists_1323 (ho : Odd 1323) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1323) ∣ p + 1 ∧ p < 1323 * 1323 :=
  ⟨7937, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1324 (ho : Odd 1324) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1324) ∣ p + 1 ∧ p < 1324 * 1324 :=
  absurd ho (by decide)
private theorem exists_1325 (ho : Odd 1325) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1325) ∣ p + 1 ∧ p < 1325 * 1325 :=
  ⟨7949, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1326 (ho : Odd 1326) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1326) ∣ p + 1 ∧ p < 1326 * 1326 :=
  absurd ho (by decide)
private theorem exists_1327 (ho : Odd 1327) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1327) ∣ p + 1 ∧ p < 1327 * 1327 :=
  ⟨15923, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1328 (ho : Odd 1328) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1328) ∣ p + 1 ∧ p < 1328 * 1328 :=
  absurd ho (by decide)
private theorem exists_1329 (ho : Odd 1329) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1329) ∣ p + 1 ∧ p < 1329 * 1329 :=
  ⟨2657, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1330 (ho : Odd 1330) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1330) ∣ p + 1 ∧ p < 1330 * 1330 :=
  absurd ho (by decide)
private theorem exists_1331 (ho : Odd 1331) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1331) ∣ p + 1 ∧ p < 1331 * 1331 :=
  ⟨5323, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1332 (ho : Odd 1332) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1332) ∣ p + 1 ∧ p < 1332 * 1332 :=
  absurd ho (by decide)
private theorem exists_1333 (ho : Odd 1333) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1333) ∣ p + 1 ∧ p < 1333 * 1333 :=
  ⟨10663, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1334 (ho : Odd 1334) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1334) ∣ p + 1 ∧ p < 1334 * 1334 :=
  absurd ho (by decide)
private theorem exists_1335 (ho : Odd 1335) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1335) ∣ p + 1 ∧ p < 1335 * 1335 :=
  ⟨8009, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1336 (ho : Odd 1336) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1336) ∣ p + 1 ∧ p < 1336 * 1336 :=
  absurd ho (by decide)
private theorem exists_1337 (ho : Odd 1337) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1337) ∣ p + 1 ∧ p < 1337 * 1337 :=
  ⟨5347, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1338 (ho : Odd 1338) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1338) ∣ p + 1 ∧ p < 1338 * 1338 :=
  absurd ho (by decide)
private theorem exists_1339 (ho : Odd 1339) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1339) ∣ p + 1 ∧ p < 1339 * 1339 :=
  ⟨2677, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1340 (ho : Odd 1340) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1340) ∣ p + 1 ∧ p < 1340 * 1340 :=
  absurd ho (by decide)
private theorem exists_1341 (ho : Odd 1341) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1341) ∣ p + 1 ∧ p < 1341 * 1341 :=
  ⟨16091, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1342 (ho : Odd 1342) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1342) ∣ p + 1 ∧ p < 1342 * 1342 :=
  absurd ho (by decide)
private theorem exists_1343 (ho : Odd 1343) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1343) ∣ p + 1 ∧ p < 1343 * 1343 :=
  ⟨21487, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1344 (ho : Odd 1344) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1344) ∣ p + 1 ∧ p < 1344 * 1344 :=
  absurd ho (by decide)
private theorem exists_1345 (ho : Odd 1345) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1345) ∣ p + 1 ∧ p < 1345 * 1345 :=
  ⟨2689, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1346 (ho : Odd 1346) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1346) ∣ p + 1 ∧ p < 1346 * 1346 :=
  absurd ho (by decide)
private theorem exists_1347 (ho : Odd 1347) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1347) ∣ p + 1 ∧ p < 1347 * 1347 :=
  ⟨2693, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1348 (ho : Odd 1348) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1348) ∣ p + 1 ∧ p < 1348 * 1348 :=
  absurd ho (by decide)
private theorem exists_1349 (ho : Odd 1349) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1349) ∣ p + 1 ∧ p < 1349 * 1349 :=
  ⟨8093, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1350 (ho : Odd 1350) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1350) ∣ p + 1 ∧ p < 1350 * 1350 :=
  absurd ho (by decide)
private theorem exists_1351 (ho : Odd 1351) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1351) ∣ p + 1 ∧ p < 1351 * 1351 :=
  ⟨18913, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1352 (ho : Odd 1352) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1352) ∣ p + 1 ∧ p < 1352 * 1352 :=
  absurd ho (by decide)
private theorem exists_1353 (ho : Odd 1353) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1353) ∣ p + 1 ∧ p < 1353 * 1353 :=
  ⟨8117, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1354 (ho : Odd 1354) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1354) ∣ p + 1 ∧ p < 1354 * 1354 :=
  absurd ho (by decide)
private theorem exists_1355 (ho : Odd 1355) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1355) ∣ p + 1 ∧ p < 1355 * 1355 :=
  ⟨5419, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1356 (ho : Odd 1356) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1356) ∣ p + 1 ∧ p < 1356 * 1356 :=
  absurd ho (by decide)
private theorem exists_1357 (ho : Odd 1357) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1357) ∣ p + 1 ∧ p < 1357 * 1357 :=
  ⟨2713, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1358 (ho : Odd 1358) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1358) ∣ p + 1 ∧ p < 1358 * 1358 :=
  absurd ho (by decide)
private theorem exists_1359 (ho : Odd 1359) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1359) ∣ p + 1 ∧ p < 1359 * 1359 :=
  ⟨27179, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1360 (ho : Odd 1360) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1360) ∣ p + 1 ∧ p < 1360 * 1360 :=
  absurd ho (by decide)
private theorem exists_1361 (ho : Odd 1361) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1361) ∣ p + 1 ∧ p < 1361 * 1361 :=
  ⟨5443, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1362 (ho : Odd 1362) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1362) ∣ p + 1 ∧ p < 1362 * 1362 :=
  absurd ho (by decide)
private theorem exists_1363 (ho : Odd 1363) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1363) ∣ p + 1 ∧ p < 1363 * 1363 :=
  ⟨10903, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1364 (ho : Odd 1364) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1364) ∣ p + 1 ∧ p < 1364 * 1364 :=
  absurd ho (by decide)
private theorem exists_1365 (ho : Odd 1365) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1365) ∣ p + 1 ∧ p < 1365 * 1365 :=
  ⟨2729, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1366 (ho : Odd 1366) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1366) ∣ p + 1 ∧ p < 1366 * 1366 :=
  absurd ho (by decide)
private theorem exists_1367 (ho : Odd 1367) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1367) ∣ p + 1 ∧ p < 1367 * 1367 :=
  ⟨13669, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1368 (ho : Odd 1368) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1368) ∣ p + 1 ∧ p < 1368 * 1368 :=
  absurd ho (by decide)
private theorem exists_1369 (ho : Odd 1369) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1369) ∣ p + 1 ∧ p < 1369 * 1369 :=
  ⟨16427, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1370 (ho : Odd 1370) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1370) ∣ p + 1 ∧ p < 1370 * 1370 :=
  absurd ho (by decide)
private theorem exists_1371 (ho : Odd 1371) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1371) ∣ p + 1 ∧ p < 1371 * 1371 :=
  ⟨2741, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1372 (ho : Odd 1372) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1372) ∣ p + 1 ∧ p < 1372 * 1372 :=
  absurd ho (by decide)
private theorem exists_1373 (ho : Odd 1373) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1373) ∣ p + 1 ∧ p < 1373 * 1373 :=
  ⟨8237, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1374 (ho : Odd 1374) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1374) ∣ p + 1 ∧ p < 1374 * 1374 :=
  absurd ho (by decide)
private theorem exists_1375 (ho : Odd 1375) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1375) ∣ p + 1 ∧ p < 1375 * 1375 :=
  ⟨2749, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1376 (ho : Odd 1376) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1376) ∣ p + 1 ∧ p < 1376 * 1376 :=
  absurd ho (by decide)
private theorem exists_1377 (ho : Odd 1377) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1377) ∣ p + 1 ∧ p < 1377 * 1377 :=
  ⟨2753, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1378 (ho : Odd 1378) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1378) ∣ p + 1 ∧ p < 1378 * 1378 :=
  absurd ho (by decide)
private theorem exists_1379 (ho : Odd 1379) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1379) ∣ p + 1 ∧ p < 1379 * 1379 :=
  ⟨8273, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1380 (ho : Odd 1380) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1380) ∣ p + 1 ∧ p < 1380 * 1380 :=
  absurd ho (by decide)
private theorem exists_1381 (ho : Odd 1381) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1381) ∣ p + 1 ∧ p < 1381 * 1381 :=
  ⟨11047, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1382 (ho : Odd 1382) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1382) ∣ p + 1 ∧ p < 1382 * 1382 :=
  absurd ho (by decide)
private theorem exists_1383 (ho : Odd 1383) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1383) ∣ p + 1 ∧ p < 1383 * 1383 :=
  ⟨5531, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1384 (ho : Odd 1384) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1384) ∣ p + 1 ∧ p < 1384 * 1384 :=
  absurd ho (by decide)
private theorem exists_1385 (ho : Odd 1385) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1385) ∣ p + 1 ∧ p < 1385 * 1385 :=
  ⟨16619, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1386 (ho : Odd 1386) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1386) ∣ p + 1 ∧ p < 1386 * 1386 :=
  absurd ho (by decide)
private theorem exists_1387 (ho : Odd 1387) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1387) ∣ p + 1 ∧ p < 1387 * 1387 :=
  ⟨19417, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1388 (ho : Odd 1388) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1388) ∣ p + 1 ∧ p < 1388 * 1388 :=
  absurd ho (by decide)
private theorem exists_1389 (ho : Odd 1389) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1389) ∣ p + 1 ∧ p < 1389 * 1389 :=
  ⟨2777, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1390 (ho : Odd 1390) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1390) ∣ p + 1 ∧ p < 1390 * 1390 :=
  absurd ho (by decide)
private theorem exists_1391 (ho : Odd 1391) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1391) ∣ p + 1 ∧ p < 1391 * 1391 :=
  ⟨5563, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1392 (ho : Odd 1392) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1392) ∣ p + 1 ∧ p < 1392 * 1392 :=
  absurd ho (by decide)
private theorem exists_1393 (ho : Odd 1393) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1393) ∣ p + 1 ∧ p < 1393 * 1393 :=
  ⟨19501, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1394 (ho : Odd 1394) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1394) ∣ p + 1 ∧ p < 1394 * 1394 :=
  absurd ho (by decide)
private theorem exists_1395 (ho : Odd 1395) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1395) ∣ p + 1 ∧ p < 1395 * 1395 :=
  ⟨2789, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1396 (ho : Odd 1396) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1396) ∣ p + 1 ∧ p < 1396 * 1396 :=
  absurd ho (by decide)
private theorem exists_1397 (ho : Odd 1397) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1397) ∣ p + 1 ∧ p < 1397 * 1397 :=
  ⟨16763, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1398 (ho : Odd 1398) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1398) ∣ p + 1 ∧ p < 1398 * 1398 :=
  absurd ho (by decide)
private theorem exists_1399 (ho : Odd 1399) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1399) ∣ p + 1 ∧ p < 1399 * 1399 :=
  ⟨2797, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1400 (ho : Odd 1400) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1400) ∣ p + 1 ∧ p < 1400 * 1400 :=
  absurd ho (by decide)
private theorem exists_1401 (ho : Odd 1401) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1401) ∣ p + 1 ∧ p < 1401 * 1401 :=
  ⟨2801, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1402 (ho : Odd 1402) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1402) ∣ p + 1 ∧ p < 1402 * 1402 :=
  absurd ho (by decide)
private theorem exists_1403 (ho : Odd 1403) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1403) ∣ p + 1 ∧ p < 1403 * 1403 :=
  ⟨14029, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1404 (ho : Odd 1404) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1404) ∣ p + 1 ∧ p < 1404 * 1404 :=
  absurd ho (by decide)
private theorem exists_1405 (ho : Odd 1405) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1405) ∣ p + 1 ∧ p < 1405 * 1405 :=
  ⟨8429, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1406 (ho : Odd 1406) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1406) ∣ p + 1 ∧ p < 1406 * 1406 :=
  absurd ho (by decide)
private theorem exists_1407 (ho : Odd 1407) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1407) ∣ p + 1 ∧ p < 1407 * 1407 :=
  ⟨16883, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1408 (ho : Odd 1408) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1408) ∣ p + 1 ∧ p < 1408 * 1408 :=
  absurd ho (by decide)
private theorem exists_1409 (ho : Odd 1409) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1409) ∣ p + 1 ∧ p < 1409 * 1409 :=
  ⟨22543, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1410 (ho : Odd 1410) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1410) ∣ p + 1 ∧ p < 1410 * 1410 :=
  absurd ho (by decide)
private theorem exists_1411 (ho : Odd 1411) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1411) ∣ p + 1 ∧ p < 1411 * 1411 :=
  ⟨11287, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1412 (ho : Odd 1412) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1412) ∣ p + 1 ∧ p < 1412 * 1412 :=
  absurd ho (by decide)
private theorem exists_1413 (ho : Odd 1413) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1413) ∣ p + 1 ∧ p < 1413 * 1413 :=
  ⟨5651, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1414 (ho : Odd 1414) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1414) ∣ p + 1 ∧ p < 1414 * 1414 :=
  absurd ho (by decide)
private theorem exists_1415 (ho : Odd 1415) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1415) ∣ p + 1 ∧ p < 1415 * 1415 :=
  ⟨5659, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1416 (ho : Odd 1416) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1416) ∣ p + 1 ∧ p < 1416 * 1416 :=
  absurd ho (by decide)
private theorem exists_1417 (ho : Odd 1417) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1417) ∣ p + 1 ∧ p < 1417 * 1417 :=
  ⟨2833, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1418 (ho : Odd 1418) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1418) ∣ p + 1 ∧ p < 1418 * 1418 :=
  absurd ho (by decide)
private theorem exists_1419 (ho : Odd 1419) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1419) ∣ p + 1 ∧ p < 1419 * 1419 :=
  ⟨2837, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1420 (ho : Odd 1420) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1420) ∣ p + 1 ∧ p < 1420 * 1420 :=
  absurd ho (by decide)
private theorem exists_1421 (ho : Odd 1421) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1421) ∣ p + 1 ∧ p < 1421 * 1421 :=
  ⟨5683, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1422 (ho : Odd 1422) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1422) ∣ p + 1 ∧ p < 1422 * 1422 :=
  absurd ho (by decide)
private theorem exists_1423 (ho : Odd 1423) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1423) ∣ p + 1 ∧ p < 1423 * 1423 :=
  ⟨8537, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1424 (ho : Odd 1424) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1424) ∣ p + 1 ∧ p < 1424 * 1424 :=
  absurd ho (by decide)
private theorem exists_1425 (ho : Odd 1425) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1425) ∣ p + 1 ∧ p < 1425 * 1425 :=
  ⟨11399, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1426 (ho : Odd 1426) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1426) ∣ p + 1 ∧ p < 1426 * 1426 :=
  absurd ho (by decide)
private theorem exists_1427 (ho : Odd 1427) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1427) ∣ p + 1 ∧ p < 1427 * 1427 :=
  ⟨17123, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1428 (ho : Odd 1428) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1428) ∣ p + 1 ∧ p < 1428 * 1428 :=
  absurd ho (by decide)
private theorem exists_1429 (ho : Odd 1429) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1429) ∣ p + 1 ∧ p < 1429 * 1429 :=
  ⟨2857, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1430 (ho : Odd 1430) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1430) ∣ p + 1 ∧ p < 1430 * 1430 :=
  absurd ho (by decide)
private theorem exists_1431 (ho : Odd 1431) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1431) ∣ p + 1 ∧ p < 1431 * 1431 :=
  ⟨2861, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1432 (ho : Odd 1432) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1432) ∣ p + 1 ∧ p < 1432 * 1432 :=
  absurd ho (by decide)
private theorem exists_1433 (ho : Odd 1433) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1433) ∣ p + 1 ∧ p < 1433 * 1433 :=
  ⟨8597, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1434 (ho : Odd 1434) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1434) ∣ p + 1 ∧ p < 1434 * 1434 :=
  absurd ho (by decide)
private theorem exists_1435 (ho : Odd 1435) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1435) ∣ p + 1 ∧ p < 1435 * 1435 :=
  ⟨8609, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1436 (ho : Odd 1436) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1436) ∣ p + 1 ∧ p < 1436 * 1436 :=
  absurd ho (by decide)
private theorem exists_1437 (ho : Odd 1437) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1437) ∣ p + 1 ∧ p < 1437 * 1437 :=
  ⟨14369, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1438 (ho : Odd 1438) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1438) ∣ p + 1 ∧ p < 1438 * 1438 :=
  absurd ho (by decide)
private theorem exists_1439 (ho : Odd 1439) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1439) ∣ p + 1 ∧ p < 1439 * 1439 :=
  ⟨14389, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1440 (ho : Odd 1440) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1440) ∣ p + 1 ∧ p < 1440 * 1440 :=
  absurd ho (by decide)
private theorem exists_1441 (ho : Odd 1441) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1441) ∣ p + 1 ∧ p < 1441 * 1441 :=
  ⟨11527, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1442 (ho : Odd 1442) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1442) ∣ p + 1 ∧ p < 1442 * 1442 :=
  absurd ho (by decide)
private theorem exists_1443 (ho : Odd 1443) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1443) ∣ p + 1 ∧ p < 1443 * 1443 :=
  ⟨20201, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1444 (ho : Odd 1444) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1444) ∣ p + 1 ∧ p < 1444 * 1444 :=
  absurd ho (by decide)
private theorem exists_1445 (ho : Odd 1445) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1445) ∣ p + 1 ∧ p < 1445 * 1445 :=
  ⟨5779, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1446 (ho : Odd 1446) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1446) ∣ p + 1 ∧ p < 1446 * 1446 :=
  absurd ho (by decide)
private theorem exists_1447 (ho : Odd 1447) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1447) ∣ p + 1 ∧ p < 1447 * 1447 :=
  ⟨8681, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1448 (ho : Odd 1448) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1448) ∣ p + 1 ∧ p < 1448 * 1448 :=
  absurd ho (by decide)
private theorem exists_1449 (ho : Odd 1449) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1449) ∣ p + 1 ∧ p < 1449 * 1449 :=
  ⟨2897, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1450 (ho : Odd 1450) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1450) ∣ p + 1 ∧ p < 1450 * 1450 :=
  absurd ho (by decide)
private theorem exists_1451 (ho : Odd 1451) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1451) ∣ p + 1 ∧ p < 1451 * 1451 :=
  ⟨40627, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1452 (ho : Odd 1452) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1452) ∣ p + 1 ∧ p < 1452 * 1452 :=
  absurd ho (by decide)
private theorem exists_1453 (ho : Odd 1453) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1453) ∣ p + 1 ∧ p < 1453 * 1453 :=
  ⟨20341, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1454 (ho : Odd 1454) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1454) ∣ p + 1 ∧ p < 1454 * 1454 :=
  absurd ho (by decide)
private theorem exists_1455 (ho : Odd 1455) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1455) ∣ p + 1 ∧ p < 1455 * 1455 :=
  ⟨2909, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1456 (ho : Odd 1456) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1456) ∣ p + 1 ∧ p < 1456 * 1456 :=
  absurd ho (by decide)
private theorem exists_1457 (ho : Odd 1457) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1457) ∣ p + 1 ∧ p < 1457 * 1457 :=
  ⟨5827, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1458 (ho : Odd 1458) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1458) ∣ p + 1 ∧ p < 1458 * 1458 :=
  absurd ho (by decide)
private theorem exists_1459 (ho : Odd 1459) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1459) ∣ p + 1 ∧ p < 1459 * 1459 :=
  ⟨2917, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1460 (ho : Odd 1460) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1460) ∣ p + 1 ∧ p < 1460 * 1460 :=
  absurd ho (by decide)
private theorem exists_1461 (ho : Odd 1461) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1461) ∣ p + 1 ∧ p < 1461 * 1461 :=
  ⟨5843, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1462 (ho : Odd 1462) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1462) ∣ p + 1 ∧ p < 1462 * 1462 :=
  absurd ho (by decide)
private theorem exists_1463 (ho : Odd 1463) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1463) ∣ p + 1 ∧ p < 1463 * 1463 :=
  ⟨5851, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1464 (ho : Odd 1464) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1464) ∣ p + 1 ∧ p < 1464 * 1464 :=
  absurd ho (by decide)
private theorem exists_1465 (ho : Odd 1465) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1465) ∣ p + 1 ∧ p < 1465 * 1465 :=
  ⟨11719, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1466 (ho : Odd 1466) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1466) ∣ p + 1 ∧ p < 1466 * 1466 :=
  absurd ho (by decide)
private theorem exists_1467 (ho : Odd 1467) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1467) ∣ p + 1 ∧ p < 1467 * 1467 :=
  ⟨5867, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1468 (ho : Odd 1468) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1468) ∣ p + 1 ∧ p < 1468 * 1468 :=
  absurd ho (by decide)
private theorem exists_1469 (ho : Odd 1469) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1469) ∣ p + 1 ∧ p < 1469 * 1469 :=
  ⟨17627, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_1470 (ho : Odd 1470) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1470) ∣ p + 1 ∧ p < 1470 * 1470 :=
  absurd ho (by decide)
private theorem exists_1471 (ho : Odd 1471) : ∃ p : ℕ, Nat.Prime p ∧ (2 * 1471) ∣ p + 1 ∧ p < 1471 * 1471 :=
  ⟨20593, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_block_1172_1191 (n : ℕ) (hlo : 1172 ≤ n) (hhi : n ≤ 1191) (ho : Odd n) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n := by
  interval_cases n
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
  · exact exists_1191 ho
private theorem exists_block_1192_1211 (n : ℕ) (hlo : 1192 ≤ n) (hhi : n ≤ 1211) (ho : Odd n) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n := by
  interval_cases n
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
  · exact exists_1211 ho
private theorem exists_block_1212_1231 (n : ℕ) (hlo : 1212 ≤ n) (hhi : n ≤ 1231) (ho : Odd n) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n := by
  interval_cases n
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
  · exact exists_1231 ho
private theorem exists_block_1232_1251 (n : ℕ) (hlo : 1232 ≤ n) (hhi : n ≤ 1251) (ho : Odd n) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n := by
  interval_cases n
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
  · exact exists_1251 ho
private theorem exists_block_1252_1271 (n : ℕ) (hlo : 1252 ≤ n) (hhi : n ≤ 1271) (ho : Odd n) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n := by
  interval_cases n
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
  · exact exists_1271 ho
private theorem exists_block_1272_1291 (n : ℕ) (hlo : 1272 ≤ n) (hhi : n ≤ 1291) (ho : Odd n) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n := by
  interval_cases n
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
  · exact exists_1291 ho
private theorem exists_block_1292_1311 (n : ℕ) (hlo : 1292 ≤ n) (hhi : n ≤ 1311) (ho : Odd n) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n := by
  interval_cases n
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
  · exact exists_1311 ho
private theorem exists_block_1312_1331 (n : ℕ) (hlo : 1312 ≤ n) (hhi : n ≤ 1331) (ho : Odd n) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n := by
  interval_cases n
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
  · exact exists_1331 ho
private theorem exists_block_1332_1351 (n : ℕ) (hlo : 1332 ≤ n) (hhi : n ≤ 1351) (ho : Odd n) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n := by
  interval_cases n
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
  · exact exists_1351 ho
private theorem exists_block_1352_1371 (n : ℕ) (hlo : 1352 ≤ n) (hhi : n ≤ 1371) (ho : Odd n) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n := by
  interval_cases n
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
  · exact exists_1371 ho
private theorem exists_block_1372_1391 (n : ℕ) (hlo : 1372 ≤ n) (hhi : n ≤ 1391) (ho : Odd n) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n := by
  interval_cases n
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
  · exact exists_1391 ho
private theorem exists_block_1392_1411 (n : ℕ) (hlo : 1392 ≤ n) (hhi : n ≤ 1411) (ho : Odd n) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n := by
  interval_cases n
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
  · exact exists_1411 ho
private theorem exists_block_1412_1431 (n : ℕ) (hlo : 1412 ≤ n) (hhi : n ≤ 1431) (ho : Odd n) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n := by
  interval_cases n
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
  · exact exists_1431 ho
private theorem exists_block_1432_1451 (n : ℕ) (hlo : 1432 ≤ n) (hhi : n ≤ 1451) (ho : Odd n) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n := by
  interval_cases n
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
  · exact exists_1451 ho
private theorem exists_block_1452_1471 (n : ℕ) (hlo : 1452 ≤ n) (hhi : n ≤ 1471) (ho : Odd n) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n := by
  interval_cases n
  · exact exists_1452 ho
  · exact exists_1453 ho
  · exact exists_1454 ho
  · exact exists_1455 ho
  · exact exists_1456 ho
  · exact exists_1457 ho
  · exact exists_1458 ho
  · exact exists_1459 ho
  · exact exists_1460 ho
  · exact exists_1461 ho
  · exact exists_1462 ho
  · exact exists_1463 ho
  · exact exists_1464 ho
  · exact exists_1465 ho
  · exact exists_1466 ho
  · exact exists_1467 ho
  · exact exists_1468 ho
  · exact exists_1469 ho
  · exact exists_1470 ho
  · exact exists_1471 ho

private theorem exists_of_range (n : ℕ) (hlo : 1172 ≤ n) (hN : n ≤ 1471) (ho : Odd n) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n := by
  rcases Nat.lt_or_ge n 1192 with h1192 | h1192
  · exact exists_block_1172_1191 n hlo (Nat.lt_succ_iff.mp h1192) ho
  rcases Nat.lt_or_ge n 1212 with h1212 | h1212
  · exact exists_block_1192_1211 n h1192 (Nat.lt_succ_iff.mp h1212) ho
  rcases Nat.lt_or_ge n 1232 with h1232 | h1232
  · exact exists_block_1212_1231 n h1212 (Nat.lt_succ_iff.mp h1232) ho
  rcases Nat.lt_or_ge n 1252 with h1252 | h1252
  · exact exists_block_1232_1251 n h1232 (Nat.lt_succ_iff.mp h1252) ho
  rcases Nat.lt_or_ge n 1272 with h1272 | h1272
  · exact exists_block_1252_1271 n h1252 (Nat.lt_succ_iff.mp h1272) ho
  rcases Nat.lt_or_ge n 1292 with h1292 | h1292
  · exact exists_block_1272_1291 n h1272 (Nat.lt_succ_iff.mp h1292) ho
  rcases Nat.lt_or_ge n 1312 with h1312 | h1312
  · exact exists_block_1292_1311 n h1292 (Nat.lt_succ_iff.mp h1312) ho
  rcases Nat.lt_or_ge n 1332 with h1332 | h1332
  · exact exists_block_1312_1331 n h1312 (Nat.lt_succ_iff.mp h1332) ho
  rcases Nat.lt_or_ge n 1352 with h1352 | h1352
  · exact exists_block_1332_1351 n h1332 (Nat.lt_succ_iff.mp h1352) ho
  rcases Nat.lt_or_ge n 1372 with h1372 | h1372
  · exact exists_block_1352_1371 n h1352 (Nat.lt_succ_iff.mp h1372) ho
  rcases Nat.lt_or_ge n 1392 with h1392 | h1392
  · exact exists_block_1372_1391 n h1372 (Nat.lt_succ_iff.mp h1392) ho
  rcases Nat.lt_or_ge n 1412 with h1412 | h1412
  · exact exists_block_1392_1411 n h1392 (Nat.lt_succ_iff.mp h1412) ho
  rcases Nat.lt_or_ge n 1432 with h1432 | h1432
  · exact exists_block_1412_1431 n h1412 (Nat.lt_succ_iff.mp h1432) ho
  rcases Nat.lt_or_ge n 1452 with h1452 | h1452
  · exact exists_block_1432_1451 n h1432 (Nat.lt_succ_iff.mp h1452) ho
  exact exists_block_1452_1471 n h1452 hN ho

def H1 : Prop :=
  ∀ n : ℕ, 1171 < n → n ≤ 1471 → Odd n → ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n

def H2 : Prop :=
  ∀ n : ℕ, 1471 < n → Odd n → ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n

theorem H1_holds : H1 := by
  intro n hlo hhi ho
  exact exists_of_range n (by omega) hhi ho

theorem main : H1 → H2 → OMA.R_oeis_a196660_R1_H2_R2_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hlo ho
  rcases Nat.lt_or_ge 1471 n with h | h
  · exact h2 n h ho
  · exact h1 n hlo h ho

end OMA.R_oeis_a196660_R1_H2_R2_H1_R1_H2_R1_H2_R1
