import OMAReductions.R_oeis_a401314_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a401314.R1.H2.R1 at n = 1300 (cases in [1151, 1300]). -/

namespace OMA.R_oeis_a401314_R1_H2_R1_H2_R1

open OMA.S_oeis_a401314

private lemma step_trans {k1 k2 x y z : ℕ} (h1 : step^[k1] x = y) (h2 : step^[k2] y = z) :
    step^[k1 + k2] x = z := by
  rw [add_comm, Function.iterate_add_apply, h1, h2]

private theorem exists_1151 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1151) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2302 = 4920) (by decide : step^[15] 4920 = 4)) (by decide : step^[11] 4 = 2))⟩
private theorem exists_1152 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1152) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 2304 = 25) (by decide : step^[15] 25 = 2))⟩
private theorem exists_1153 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1153) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2306 = 617) (by decide : step^[15] 617 = 1322)) (by decide : step^[15] 1322 = 60)) (by decide : step^[15] 60 = 790)) (by decide : step^[15] 790 = 850)) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_1154 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1154) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2308 = 51) (by decide : step^[15] 51 = 55)) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_1155 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1155) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 2310 = 106) (by decide : step^[5] 106 = 2))⟩
private theorem exists_1156 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1156) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 2312 = 106) (by decide : step^[5] 106 = 2))⟩
private theorem exists_1157 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1157) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 2314 = 106) (by decide : step^[5] 106 = 2))⟩
private theorem exists_1158 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1158) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2316 = 206) (by decide : step^[15] 206 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_1159 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1159) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2318 = 2482) (by decide : step^[15] 2482 = 4)) (by decide : step^[11] 4 = 2))⟩
private theorem exists_1160 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1160) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2320 = 2482) (by decide : step^[15] 2482 = 4)) (by decide : step^[11] 4 = 2))⟩
private theorem exists_1161 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1161) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2322 = 2483) (by decide : step^[15] 2483 = 127330)) (by decide : step^[15] 127330 = 1416)) (by decide : step^[15] 1416 = 31)) (by decide : step^[15] 31 = 68)) (by decide : step^[15] 68 = 890)) (by decide : step^[15] 890 = 958)) (by decide : step^[15] 958 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_1162 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1162) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2324 = 29798) (by decide : step^[15] 29798 = 2652)) (by decide : step^[15] 2652 = 2834)) (by decide : step^[15] 2834 = 758)) (by decide : step^[15] 758 = 203)) (by decide : step^[15] 203 = 4)) (by decide : step^[11] 4 = 2))⟩
private theorem exists_1163 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1163) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2326 = 1246) (by decide : step^[15] 1246 = 666)) (by decide : step^[15] 666 = 60)) (by decide : step^[15] 60 = 790)) (by decide : step^[15] 790 = 850)) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_1164 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1164) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2328 = 1246) (by decide : step^[15] 1246 = 666)) (by decide : step^[15] 666 = 60)) (by decide : step^[15] 60 = 790)) (by decide : step^[15] 790 = 850)) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_1165 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1165) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2330 = 214) (by decide : step^[15] 214 = 116)) (by decide : step^[15] 116 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_1166 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1166) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2332 = 7478) (by decide : step^[15] 7478 = 7988)) (by decide : step^[15] 7988 = 17063)) (by decide : step^[15] 17063 = 18222)) (by decide : step^[15] 18222 = 406)) (by decide : step^[15] 406 = 4)) (by decide : step^[11] 4 = 2))⟩
private theorem exists_1167 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1167) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 2334 = 8) (by decide : step^[5] 8 = 2))⟩
private theorem exists_1168 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1168) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2336 = 314) (by decide : step^[15] 314 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_1169 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1169) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2338 = 104) (by decide : step^[15] 104 = 58)) (by decide : step^[11] 58 = 2))⟩
private theorem exists_1170 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1170) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2340 = 5002) (by decide : step^[15] 5002 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_1171 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1171) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2342 = 418) (by decide : step^[15] 418 = 9)) (by decide : step^[12] 9 = 2))⟩
private theorem exists_1172 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1172) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2344 = 2506) (by decide : step^[15] 2506 = 674)) (by decide : step^[15] 674 = 60)) (by decide : step^[15] 60 = 790)) (by decide : step^[15] 790 = 850)) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_1173 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1173) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2346 = 214) (by decide : step^[15] 214 = 116)) (by decide : step^[15] 116 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_1174 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1174) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2348 = 2510) (by decide : step^[15] 2510 = 1341)) (by decide : step^[15] 1341 = 718)) (by decide : step^[15] 718 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_1175 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1175) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2350 = 214) (by decide : step^[15] 214 = 116)) (by decide : step^[15] 116 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_1176 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1176) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2352 = 1258) (by decide : step^[15] 1258 = 58)) (by decide : step^[11] 58 = 2))⟩
private theorem exists_1177 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1177) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 2354 = 106) (by decide : step^[5] 106 = 2))⟩
private theorem exists_1178 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1178) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2356 = 2517) (by decide : step^[15] 2517 = 672)) (by decide : step^[15] 672 = 182)) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_1179 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1179) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2358 = 1260) (by decide : step^[15] 1260 = 14)) (by decide : step^[10] 14 = 2))⟩
private theorem exists_1180 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1180) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2360 = 214) (by decide : step^[15] 214 = 116)) (by decide : step^[15] 116 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_1181 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1181) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2362 = 105) (by decide : step^[15] 105 = 9)) (by decide : step^[12] 9 = 2))⟩
private theorem exists_1182 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1182) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2364 = 52) (by decide : step^[15] 52 = 58)) (by decide : step^[11] 58 = 2))⟩
private theorem exists_1183 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1183) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2366 = 5057) (by decide : step^[15] 5057 = 112)) (by decide : step^[15] 112 = 2914)) (by decide : step^[15] 2914 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_1184 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1184) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2368 = 1265) (by decide : step^[15] 1265 = 58)) (by decide : step^[11] 58 = 2))⟩
private theorem exists_1185 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1185) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2370 = 1268) (by decide : step^[15] 1268 = 1355)) (by decide : step^[15] 1355 = 242)) (by decide : step^[15] 242 = 131)) (by decide : step^[15] 131 = 141)) (by decide : step^[15] 141 = 303)) (by decide : step^[15] 303 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_1186 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1186) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2372 = 2534) (by decide : step^[15] 2534 = 226)) (by decide : step^[5] 226 = 2))⟩
private theorem exists_1187 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1187) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 2374 = 212) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_1188 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1188) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2376 = 635) (by decide : step^[15] 635 = 682)) (by decide : step^[4] 682 = 2))⟩
private theorem exists_1189 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1189) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 2378 = 212) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_1190 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1190) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 2380 = 106) (by decide : step^[5] 106 = 2))⟩
private theorem exists_1191 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1191) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2382 = 2546) (by decide : step^[15] 2546 = 113)) (by decide : step^[5] 113 = 2))⟩
private theorem exists_1192 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1192) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 2384 = 318) (by decide : step^[15] 318 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_1193 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1193) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2386 = 5102) (by decide : step^[15] 5102 = 10906)) (by decide : step^[15] 10906 = 1943)) (by decide : step^[15] 1943 = 86)) (by decide : step^[15] 86 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_1194 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1194) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2388 = 122470) (by decide : step^[15] 122470 = 908)) (by decide : step^[15] 908 = 1943)) (by decide : step^[15] 1943 = 86)) (by decide : step^[15] 86 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_1195 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1195) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2390 = 53) (by decide : step^[15] 53 = 350)) (by decide : step^[15] 350 = 754)) (by decide : step^[15] 754 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_1196 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1196) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 2392 = 320) (by decide : step^[15] 320 = 86)) (by decide : step^[15] 86 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_1197 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1197) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2394 = 107) (by decide : step^[15] 107 = 116)) (by decide : step^[15] 116 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_1198 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1198) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 2396 = 1282) (by decide : step^[15] 1282 = 28)) (by decide : step^[15] 28 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_1199 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1199) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 2398 = 213) (by decide : step^[15] 213 = 114)) (by decide : step^[15] 114 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_1200 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1200) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2400 = 107) (by decide : step^[15] 107 = 116)) (by decide : step^[15] 116 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_1201 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1201) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2402 = 1294) (by decide : step^[15] 1294 = 58)) (by decide : step^[11] 58 = 2))⟩
private theorem exists_1202 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1202) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 2404 = 1286) (by decide : step^[15] 1286 = 2))⟩
private theorem exists_1203 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1203) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2406 = 215) (by decide : step^[15] 215 = 9)) (by decide : step^[12] 9 = 2))⟩
private theorem exists_1204 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1204) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2408 = 107) (by decide : step^[15] 107 = 116)) (by decide : step^[15] 116 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_1205 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1205) = 2 :=
  ⟨9, by decide⟩
private theorem exists_1206 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1206) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2412 = 215) (by decide : step^[15] 215 = 9)) (by decide : step^[12] 9 = 2))⟩
private theorem exists_1207 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1207) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 2414 = 2582) (by decide : step^[15] 2582 = 57)) (by decide : step^[15] 57 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_1208 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1208) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 2416 = 30982) (by decide : step^[15] 30982 = 346)) (by decide : step^[15] 346 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_1209 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1209) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2418 = 2590) (by decide : step^[15] 2590 = 9)) (by decide : step^[12] 9 = 2))⟩
private theorem exists_1210 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1210) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2420 = 31030) (by decide : step^[15] 31030 = 16569)) (by decide : step^[15] 16569 = 17698)) (by decide : step^[15] 17698 = 394)) (by decide : step^[15] 394 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_1211 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1211) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 2422 = 5182) (by decide : step^[15] 5182 = 230)) (by decide : step^[15] 230 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_1212 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1212) = 2 :=
  ⟨9, by decide⟩
private theorem exists_1213 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1213) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 2426 = 650) (by decide : step^[15] 650 = 2))⟩
private theorem exists_1214 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1214) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2428 = 324) (by decide : step^[15] 324 = 347)) (by decide : step^[15] 347 = 15)) (by decide : step^[15] 15 = 206)) (by decide : step^[15] 206 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_1215 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1215) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2430 = 5194) (by decide : step^[15] 5194 = 231)) (by decide : step^[15] 231 = 20)) (by decide : step^[15] 20 = 274)) (by decide : step^[15] 274 = 296)) (by decide : step^[15] 296 = 159)) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_1216 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1216) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 2432 = 81) (by decide : step^[14] 81 = 2))⟩
private theorem exists_1217 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1217) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2434 = 13) (by decide : step^[15] 13 = 182)) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_1218 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1218) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2436 = 1301) (by decide : step^[15] 1301 = 350)) (by decide : step^[15] 350 = 754)) (by decide : step^[15] 754 = 809)) (by decide : step^[15] 809 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_1219 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1219) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2438 = 54) (by decide : step^[15] 54 = 60)) (by decide : step^[15] 60 = 790)) (by decide : step^[15] 790 = 850)) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_1220 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1220) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2440 = 54) (by decide : step^[15] 54 = 60)) (by decide : step^[15] 60 = 790)) (by decide : step^[15] 790 = 850)) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_1221 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1221) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 2442 = 14) (by decide : step^[10] 14 = 2))⟩
private theorem exists_1222 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1222) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2444 = 217) (by decide : step^[15] 217 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_1223 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1223) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2446 = 54) (by decide : step^[15] 54 = 60)) (by decide : step^[15] 60 = 790)) (by decide : step^[15] 790 = 850)) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_1224 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1224) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2448 = 654) (by decide : step^[15] 654 = 701)) (by decide : step^[15] 701 = 15)) (by decide : step^[15] 15 = 206)) (by decide : step^[15] 206 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_1225 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1225) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2450 = 27) (by decide : step^[15] 27 = 60)) (by decide : step^[15] 60 = 790)) (by decide : step^[15] 790 = 850)) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_1226 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1226) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2452 = 1310) (by decide : step^[15] 1310 = 2806)) (by decide : step^[15] 2806 = 62)) (by decide : step^[15] 62 = 68)) (by decide : step^[15] 68 = 890)) (by decide : step^[15] 890 = 958)) (by decide : step^[15] 958 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_1227 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1227) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2454 = 27) (by decide : step^[15] 27 = 60)) (by decide : step^[15] 60 = 790)) (by decide : step^[15] 790 = 850)) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_1228 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1228) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2456 = 27) (by decide : step^[15] 27 = 60)) (by decide : step^[15] 60 = 790)) (by decide : step^[15] 790 = 850)) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_1229 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1229) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 2458 = 4) (by decide : step^[11] 4 = 2))⟩
private theorem exists_1230 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1230) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 2460 = 328) (by decide : step^[15] 328 = 178)) (by decide : step^[15] 178 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_1231 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1231) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 2462 = 438) (by decide : step^[15] 438 = 19)) (by decide : step^[15] 19 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_1232 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1232) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 2464 = 14) (by decide : step^[10] 14 = 2))⟩
private theorem exists_1233 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1233) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2466 = 1322) (by decide : step^[15] 1322 = 60)) (by decide : step^[15] 60 = 790)) (by decide : step^[15] 790 = 850)) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_1234 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1234) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2468 = 110) (by decide : step^[15] 110 = 242)) (by decide : step^[15] 242 = 131)) (by decide : step^[15] 131 = 141)) (by decide : step^[15] 141 = 303)) (by decide : step^[15] 303 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_1235 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1235) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2470 = 440) (by decide : step^[15] 440 = 242)) (by decide : step^[15] 242 = 131)) (by decide : step^[15] 131 = 141)) (by decide : step^[15] 141 = 303)) (by decide : step^[15] 303 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_1236 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1236) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2472 = 2642) (by decide : step^[15] 2642 = 5650)) (by decide : step^[15] 5650 = 1509)) (by decide : step^[15] 1509 = 1618)) (by decide : step^[15] 1618 = 866)) (by decide : step^[15] 866 = 1)) (by decide : step^[2] 1 = 2))⟩
private theorem exists_1237 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1237) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 2474 = 10) (by decide : step^[1] 10 = 2))⟩
private theorem exists_1238 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1238) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 2476 = 14) (by decide : step^[10] 14 = 2))⟩
private theorem exists_1239 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1239) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2478 = 110) (by decide : step^[15] 110 = 242)) (by decide : step^[15] 242 = 131)) (by decide : step^[15] 131 = 141)) (by decide : step^[15] 141 = 303)) (by decide : step^[15] 303 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_1240 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1240) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 2480 = 15902) (by decide : step^[15] 15902 = 118)) (by decide : step^[15] 118 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_1241 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1241) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 2482 = 4) (by decide : step^[11] 4 = 2))⟩
private theorem exists_1242 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1242) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 2484 = 2654) (by decide : step^[15] 2654 = 1418)) (by decide : step^[15] 1418 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_1243 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1243) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 2486 = 221) (by decide : step^[15] 221 = 238)) (by decide : step^[15] 238 = 22)) (by decide : step^[8] 22 = 2))⟩
private theorem exists_1244 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1244) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2488 = 55) (by decide : step^[15] 55 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_1245 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1245) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2490 = 222) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_1246 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1246) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2492 = 31954) (by decide : step^[15] 31954 = 68254)) (by decide : step^[15] 68254 = 72890)) (by decide : step^[15] 72890 = 67)) (by decide : step^[15] 67 = 18)) (by decide : step^[12] 18 = 2))⟩
private theorem exists_1247 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1247) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2494 = 2666) (by decide : step^[15] 2666 = 242)) (by decide : step^[15] 242 = 131)) (by decide : step^[15] 131 = 141)) (by decide : step^[15] 141 = 303)) (by decide : step^[15] 303 = 162)) (by decide : step^[14] 162 = 2))⟩
private theorem exists_1248 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1248) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2496 = 333) (by decide : step^[15] 333 = 8566)) (by decide : step^[15] 8566 = 762)) (by decide : step^[15] 762 = 68)) (by decide : step^[15] 68 = 890)) (by decide : step^[15] 890 = 958)) (by decide : step^[15] 958 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_1249 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1249) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2498 = 2672) (by decide : step^[15] 2672 = 34262)) (by decide : step^[15] 34262 = 1524)) (by decide : step^[15] 1524 = 39094)) (by decide : step^[15] 39094 = 41750)) (by decide : step^[15] 41750 = 44590)) (by decide : step^[15] 44590 = 7937)) (by decide : step^[15] 7937 = 178)) (by decide : step^[15] 178 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_1250 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1250) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2500 = 1335) (by decide : step^[15] 1335 = 17122)) (by decide : step^[14] 17122 = 2))⟩
private theorem exists_1251 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1251) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 2502 = 10) (by decide : step^[1] 10 = 2))⟩
private theorem exists_1252 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1252) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2504 = 670) (by decide : step^[15] 670 = 1438)) (by decide : step^[15] 1438 = 6154)) (by decide : step^[15] 6154 = 70)) (by decide : step^[7] 70 = 2))⟩
private theorem exists_1253 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1253) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2506 = 674) (by decide : step^[15] 674 = 60)) (by decide : step^[15] 60 = 790)) (by decide : step^[15] 790 = 850)) (by decide : step^[15] 850 = 1822)) (by decide : step^[15] 1822 = 40)) (by decide : step^[13] 40 = 2))⟩
private theorem exists_1254 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1254) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 2508 = 4) (by decide : step^[11] 4 = 2))⟩
private theorem exists_1255 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1255) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2510 = 1341) (by decide : step^[15] 1341 = 718)) (by decide : step^[15] 718 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_1256 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1256) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2512 = 671) (by decide : step^[15] 671 = 2870)) (by decide : step^[15] 2870 = 255)) (by decide : step^[15] 255 = 26242)) (by decide : step^[15] 26242 = 24)) (by decide : step^[14] 24 = 2))⟩
private theorem exists_1257 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1257) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 2514 = 4) (by decide : step^[11] 4 = 2))⟩
private theorem exists_1258 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1258) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2516 = 32258) (by decide : step^[15] 32258 = 359)) (by decide : step^[15] 359 = 1538)) (by decide : step^[15] 1538 = 17)) (by decide : step^[6] 17 = 2))⟩
private theorem exists_1259 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1259) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 2518 = 1346) (by decide : step^[15] 1346 = 180)) (by decide : step^[15] 180 = 98)) (by decide : step^[15] 98 = 2))⟩
private theorem exists_1260 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1260) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 2520 = 14) (by decide : step^[10] 14 = 2))⟩
private theorem exists_1261 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1261) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 2522 = 58) (by decide : step^[11] 58 = 2))⟩
private theorem exists_1262 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1262) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2524 = 1349) (by decide : step^[15] 1349 = 722)) (by decide : step^[15] 722 = 32)) (by decide : step^[15] 32 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_1263 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1263) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2526 = 5399) (by decide : step^[15] 5399 = 5766)) (by decide : step^[15] 5766 = 128)) (by decide : step^[15] 128 = 35)) (by decide : step^[15] 35 = 466)) (by decide : step^[15] 466 = 502)) (by decide : step^[15] 502 = 539)) (by decide : step^[15] 539 = 1154)) (by decide : step^[15] 1154 = 26)) (by decide : step^[4] 26 = 2))⟩
private theorem exists_1264 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1264) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 2528 = 338) (by decide : step^[15] 338 = 728)) (by decide : step^[15] 728 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_1265 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1265) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 2530 = 58) (by decide : step^[11] 58 = 2))⟩
private theorem exists_1266 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1266) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (by decide : step^[15] 2532 = 1354) (by decide : step^[15] 1354 = 2914)) (by decide : step^[15] 2914 = 5)) (by decide : step^[7] 5 = 2))⟩
private theorem exists_1267 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1267) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 2534 = 226) (by decide : step^[5] 226 = 2))⟩
private theorem exists_1268 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1268) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 2536 = 226) (by decide : step^[5] 226 = 2))⟩
private theorem exists_1269 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1269) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 2538 = 9) (by decide : step^[12] 9 = 2))⟩
private theorem exists_1270 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1270) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 2540 = 58) (by decide : step^[11] 58 = 2))⟩
private theorem exists_1271 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1271) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 2542 = 113) (by decide : step^[5] 113 = 2))⟩
private theorem exists_1272 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1272) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2544 = 679) (by decide : step^[15] 679 = 726)) (by decide : step^[15] 726 = 32)) (by decide : step^[15] 32 = 10)) (by decide : step^[1] 10 = 2))⟩
private theorem exists_1273 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1273) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 2546 = 113) (by decide : step^[5] 113 = 2))⟩
private theorem exists_1274 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1274) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2548 = 65338) (by decide : step^[15] 65338 = 2907)) (by decide : step^[15] 2907 = 3106)) (by decide : step^[15] 3106 = 142)) (by decide : step^[15] 142 = 77)) (by decide : step^[15] 77 = 83)) (by decide : step^[15] 83 = 2158)) (by decide : step^[15] 2158 = 384)) (by decide : step^[15] 384 = 106)) (by decide : step^[5] 106 = 2))⟩
private theorem exists_1275 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1275) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2550 = 2726) (by decide : step^[15] 2726 = 11662)) (by decide : step^[15] 11662 = 21)) (by decide : step^[15] 21 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_1276 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1276) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2552 = 2734) (by decide : step^[15] 2734 = 30)) (by decide : step^[11] 30 = 2))⟩
private theorem exists_1277 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1277) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2554 = 455) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_1278 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1278) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2556 = 1365) (by decide : step^[15] 1365 = 182)) (by decide : step^[15] 182 = 197)) (by decide : step^[15] 197 = 212)) (by decide : step^[15] 212 = 455)) (by decide : step^[15] 455 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_1279 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1279) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2558 = 10934) (by decide : step^[15] 10934 = 486)) (by decide : step^[15] 486 = 526)) (by decide : step^[15] 526 = 566)) (by decide : step^[15] 566 = 1214)) (by decide : step^[15] 1214 = 650)) (by decide : step^[15] 650 = 2))⟩
private theorem exists_1280 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1280) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 2560 = 14) (by decide : step^[10] 14 = 2))⟩
private theorem exists_1281 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1281) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2562 = 28) (by decide : step^[15] 28 = 8)) (by decide : step^[5] 8 = 2))⟩
private theorem exists_1282 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1282) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2564 = 1370) (by decide : step^[15] 1370 = 15)) (by decide : step^[15] 15 = 206)) (by decide : step^[15] 206 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_1283 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1283) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2566 = 114) (by decide : step^[15] 114 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_1284 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1284) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2568 = 114) (by decide : step^[15] 114 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_1285 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1285) = 2 :=
  ⟨15, by decide⟩
private theorem exists_1286 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1286) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2572 = 1374) (by decide : step^[15] 1374 = 122)) (by decide : step^[12] 122 = 2))⟩
private theorem exists_1287 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1287) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2574 = 5506) (by decide : step^[15] 5506 = 62)) (by decide : step^[15] 62 = 68)) (by decide : step^[15] 68 = 890)) (by decide : step^[15] 890 = 958)) (by decide : step^[15] 958 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_1288 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1288) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2576 = 2753) (by decide : step^[15] 2753 = 62)) (by decide : step^[15] 62 = 68)) (by decide : step^[15] 68 = 890)) (by decide : step^[15] 890 = 958)) (by decide : step^[15] 958 = 4102)) (by decide : step^[15] 4102 = 46)) (by decide : step^[9] 46 = 2))⟩
private theorem exists_1289 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1289) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2578 = 689) (by decide : step^[15] 689 = 15)) (by decide : step^[15] 15 = 206)) (by decide : step^[15] 206 = 222)) (by decide : step^[15] 222 = 239)) (by decide : step^[15] 239 = 1025)) (by decide : step^[15] 1025 = 11)) (by decide : step^[8] 11 = 2))⟩
private theorem exists_1290 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1290) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2580 = 2756) (by decide : step^[15] 2756 = 1472)) (by decide : step^[15] 1472 = 393)) (by decide : step^[15] 393 = 422)) (by decide : step^[15] 422 = 38)) (by decide : step^[13] 38 = 2))⟩
private theorem exists_1291 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1291) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2582 = 57) (by decide : step^[15] 57 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_1292 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1292) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2584 = 57) (by decide : step^[15] 57 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_1293 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1293) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2586 = 116) (by decide : step^[15] 116 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_1294 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1294) = 2 :=
  ⟨_, (step_trans (step_trans (by decide : step^[15] 2588 = 57) (by decide : step^[15] 57 = 34)) (by decide : step^[6] 34 = 2))⟩
private theorem exists_1295 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1295) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 2590 = 9) (by decide : step^[12] 9 = 2))⟩
private theorem exists_1296 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1296) = 2 :=
  ⟨_, (step_trans (by decide : step^[15] 2592 = 58) (by decide : step^[11] 58 = 2))⟩
private theorem exists_1297 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1297) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2594 = 116) (by decide : step^[15] 116 = 125)) (by decide : step^[15] 125 = 3238)) (by decide : step^[15] 3238 = 288)) (by decide : step^[15] 288 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_1298 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1298) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2596 = 2774) (by decide : step^[15] 2774 = 123)) (by decide : step^[15] 123 = 134)) (by decide : step^[15] 134 = 6)) (by decide : step^[3] 6 = 2))⟩
private theorem exists_1299 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1299) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2598 = 231) (by decide : step^[15] 231 = 20)) (by decide : step^[15] 20 = 274)) (by decide : step^[15] 274 = 296)) (by decide : step^[15] 296 = 159)) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩
private theorem exists_1300 : ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * 1300) = 2 :=
  ⟨_, (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 2600 = 231) (by decide : step^[15] 231 = 20)) (by decide : step^[15] 20 = 274)) (by decide : step^[15] 274 = 296)) (by decide : step^[15] 296 = 159)) (by decide : step^[15] 159 = 683)) (by decide : step^[15] 683 = 7)) (by decide : step^[10] 7 = 2))⟩

private theorem block_1151_1175 (n : ℕ) (hlo : 1151 ≤ n) (hhi : n ≤ 1175) :
    ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * n) = 2 := by
  interval_cases n
  · exact exists_1151
  · exact exists_1152
  · exact exists_1153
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
  · exact exists_1174
  · exact exists_1175
private theorem block_1176_1200 (n : ℕ) (hlo : 1176 ≤ n) (hhi : n ≤ 1200) :
    ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * n) = 2 := by
  interval_cases n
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
  · exact exists_1194
  · exact exists_1195
  · exact exists_1196
  · exact exists_1197
  · exact exists_1198
  · exact exists_1199
  · exact exists_1200
private theorem block_1201_1225 (n : ℕ) (hlo : 1201 ≤ n) (hhi : n ≤ 1225) :
    ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * n) = 2 := by
  interval_cases n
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
private theorem block_1226_1250 (n : ℕ) (hlo : 1226 ≤ n) (hhi : n ≤ 1250) :
    ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * n) = 2 := by
  interval_cases n
  · exact exists_1226
  · exact exists_1227
  · exact exists_1228
  · exact exists_1229
  · exact exists_1230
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
private theorem block_1251_1275 (n : ℕ) (hlo : 1251 ≤ n) (hhi : n ≤ 1275) :
    ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * n) = 2 := by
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
  · exact exists_1271
  · exact exists_1272
  · exact exists_1273
  · exact exists_1274
  · exact exists_1275
private theorem block_1276_1300 (n : ℕ) (hlo : 1276 ≤ n) (hhi : n ≤ 1300) :
    ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * n) = 2 := by
  interval_cases n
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
  · exact exists_1294
  · exact exists_1295
  · exact exists_1296
  · exact exists_1297
  · exact exists_1298
  · exact exists_1299
  · exact exists_1300

private theorem of_range (n : ℕ) (hlo : 1151 ≤ n) (hN : n ≤ 1300) :
    ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * n) = 2 := by
  rcases Nat.lt_or_ge n 1176 with h1176 | h1176
  · exact block_1151_1175 n hlo (Nat.lt_succ_iff.mp h1176)
  rcases Nat.lt_or_ge n 1201 with h1201 | h1201
  · exact block_1176_1200 n h1176 (Nat.lt_succ_iff.mp h1201)
  rcases Nat.lt_or_ge n 1226 with h1226 | h1226
  · exact block_1201_1225 n h1201 (Nat.lt_succ_iff.mp h1226)
  rcases Nat.lt_or_ge n 1251 with h1251 | h1251
  · exact block_1226_1250 n h1226 (Nat.lt_succ_iff.mp h1251)
  rcases Nat.lt_or_ge n 1276 with h1276 | h1276
  · exact block_1251_1275 n h1251 (Nat.lt_succ_iff.mp h1276)
  exact block_1276_1300 n h1276 hN

def H1 : Prop := ∀ n : ℕ, 1150 < n → n ≤ 1300 → ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * n) = 2

def H2 : Prop := ∀ n : ℕ, 1300 < n → ∃ k : ℕ, OMA.S_oeis_a401314.step^[k] (2 * n) = 2

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 1151 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a401314_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 1300
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a401314_R1_H2_R1_H2_R1
