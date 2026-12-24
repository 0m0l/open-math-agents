import OMAReductions.R_oeis_a331272_R1
import Mathlib

/-! Threshold split for H4 of oeis-a331272.R1 at m = 750.
    Proves all 150 cases with 1 ≤ m ≤ 750 and m % 5 = 4. -/

namespace OMA.R_oeis_a331272_R1_H4_R1

open OMA.S_oeis_a331272

private lemma reach_of_iter {a b k : ℕ} (h1 : f^[k] a = b) (h2 : ∃ n : ℕ, T b n = 1) :
    ∃ n : ℕ, T a n = 1 := by
  rcases h2 with ⟨n, hn⟩
  exact ⟨n + k, by unfold T at hn ⊢; rw [Function.iterate_add_apply, h1]; exact hn⟩

private theorem reach_1 : ∃ n : ℕ, T 1 n = 1 := ⟨0, rfl⟩
private theorem reach_4 : ∃ n : ℕ, T 4 n = 1 := reach_of_iter (by decide : f^[3] 4 = 1) reach_1
private theorem reach_415 : ∃ n : ℕ, T 415 n = 1 := reach_of_iter (by decide : f^[5] 415 = 4) reach_4
private theorem reach_47 : ∃ n : ℕ, T 47 n = 1 := reach_of_iter (by decide : f^[5] 47 = 415) reach_415
private theorem reach_160 : ∃ n : ℕ, T 160 n = 1 := reach_of_iter (by decide : f^[5] 160 = 47) reach_47
private theorem reach_17 : ∃ n : ℕ, T 17 n = 1 := reach_of_iter (by decide : f^[5] 17 = 160) reach_160
private theorem reach_55 : ∃ n : ℕ, T 55 n = 1 := reach_of_iter (by decide : f^[5] 55 = 17) reach_17
private theorem reach_9 : ∃ n : ℕ, T 9 n = 1 := reach_of_iter (by decide : f^[1] 9 = 55) reach_55
private theorem reach_14 : ∃ n : ℕ, T 14 n = 1 := reach_of_iter (by decide : f^[2] 14 = 17) reach_17
private theorem reach_10 : ∃ n : ℕ, T 10 n = 1 := reach_of_iter (by decide : f^[5] 10 = 4) reach_4
private theorem reach_34 : ∃ n : ℕ, T 34 n = 1 := reach_of_iter (by decide : f^[5] 34 = 10) reach_10
private theorem reach_115 : ∃ n : ℕ, T 115 n = 1 := reach_of_iter (by decide : f^[5] 115 = 34) reach_34
private theorem reach_19 : ∃ n : ℕ, T 19 n = 1 := reach_of_iter (by decide : f^[1] 19 = 115) reach_115
private theorem reach_29 : ∃ n : ℕ, T 29 n = 1 := reach_of_iter (by decide : f^[5] 29 = 9) reach_9
private theorem reach_24 : ∃ n : ℕ, T 24 n = 1 := reach_of_iter (by decide : f^[2] 24 = 29) reach_29
private theorem reach_39 : ∃ n : ℕ, T 39 n = 1 := reach_of_iter (by decide : f^[2] 39 = 47) reach_47
private theorem reach_33 : ∃ n : ℕ, T 33 n = 1 := reach_of_iter (by decide : f^[5] 33 = 10) reach_10
private theorem reach_112 : ∃ n : ℕ, T 112 n = 1 := reach_of_iter (by decide : f^[5] 112 = 33) reach_33
private theorem reach_385 : ∃ n : ℕ, T 385 n = 1 := reach_of_iter (by decide : f^[5] 385 = 112) reach_112
private theorem reach_44 : ∃ n : ℕ, T 44 n = 1 := reach_of_iter (by decide : f^[5] 44 = 385) reach_385
private theorem reach_104 : ∃ n : ℕ, T 104 n = 1 := reach_of_iter (by decide : f^[5] 104 = 1) reach_1
private theorem reach_355 : ∃ n : ℕ, T 355 n = 1 := reach_of_iter (by decide : f^[5] 355 = 104) reach_104
private theorem reach_49 : ∃ n : ℕ, T 49 n = 1 := reach_of_iter (by decide : f^[3] 49 = 355) reach_355
private theorem reach_13 : ∃ n : ℕ, T 13 n = 1 := reach_of_iter (by decide : f^[5] 13 = 4) reach_4
private theorem reach_54 : ∃ n : ℕ, T 54 n = 1 := reach_of_iter (by decide : f^[3] 54 = 13) reach_13
private theorem reach_59 : ∃ n : ℕ, T 59 n = 1 := reach_of_iter (by decide : f^[1] 59 = 355) reach_355
private theorem reach_64 : ∃ n : ℕ, T 64 n = 1 := reach_of_iter (by decide : f^[1] 64 = 385) reach_385
private theorem reach_69 : ∃ n : ℕ, T 69 n = 1 := reach_of_iter (by decide : f^[1] 69 = 415) reach_415
private theorem reach_358 : ∃ n : ℕ, T 358 n = 1 := reach_of_iter (by decide : f^[5] 358 = 104) reach_104
private theorem reach_1241 : ∃ n : ℕ, T 1241 n = 1 := reach_of_iter (by decide : f^[5] 1241 = 358) reach_358
private theorem reach_4305 : ∃ n : ℕ, T 4305 n = 1 := reach_of_iter (by decide : f^[5] 4305 = 1241) reach_1241
private theorem reach_14925 : ∃ n : ℕ, T 14925 n = 1 := reach_of_iter (by decide : f^[5] 14925 = 4305) reach_4305
private theorem reach_1726 : ∃ n : ℕ, T 1726 n = 1 := reach_of_iter (by decide : f^[5] 1726 = 14925) reach_14925
private theorem reach_5990 : ∃ n : ℕ, T 5990 n = 1 := reach_of_iter (by decide : f^[5] 5990 = 1726) reach_1726
private theorem reach_692 : ∃ n : ℕ, T 692 n = 1 := reach_of_iter (by decide : f^[5] 692 = 5990) reach_5990
private theorem reach_2402 : ∃ n : ℕ, T 2402 n = 1 := reach_of_iter (by decide : f^[5] 2402 = 692) reach_692
private theorem reach_8335 : ∃ n : ℕ, T 8335 n = 1 := reach_of_iter (by decide : f^[5] 8335 = 2402) reach_2402
private theorem reach_964 : ∃ n : ℕ, T 964 n = 1 := reach_of_iter (by decide : f^[5] 964 = 8335) reach_8335
private theorem reach_3345 : ∃ n : ℕ, T 3345 n = 1 := reach_of_iter (by decide : f^[5] 3345 = 964) reach_964
private theorem reach_386 : ∃ n : ℕ, T 386 n = 1 := reach_of_iter (by decide : f^[5] 386 = 3345) reach_3345
private theorem reach_1337 : ∃ n : ℕ, T 1337 n = 1 := reach_of_iter (by decide : f^[5] 1337 = 386) reach_386
private theorem reach_4640 : ∃ n : ℕ, T 4640 n = 1 := reach_of_iter (by decide : f^[5] 4640 = 1337) reach_1337
private theorem reach_16105 : ∃ n : ℕ, T 16105 n = 1 := reach_of_iter (by decide : f^[5] 16105 = 4640) reach_4640
private theorem reach_1863 : ∃ n : ℕ, T 1863 n = 1 := reach_of_iter (by decide : f^[5] 1863 = 16105) reach_16105
private theorem reach_6465 : ∃ n : ℕ, T 6465 n = 1 := reach_of_iter (by decide : f^[5] 6465 = 1863) reach_1863
private theorem reach_747 : ∃ n : ℕ, T 747 n = 1 := reach_of_iter (by decide : f^[5] 747 = 6465) reach_6465
private theorem reach_2590 : ∃ n : ℕ, T 2590 n = 1 := reach_of_iter (by decide : f^[5] 2590 = 747) reach_747
private theorem reach_299 : ∃ n : ℕ, T 299 n = 1 := reach_of_iter (by decide : f^[5] 299 = 2590) reach_2590
private theorem reach_1035 : ∃ n : ℕ, T 1035 n = 1 := reach_of_iter (by decide : f^[5] 1035 = 299) reach_299
private theorem reach_119 : ∃ n : ℕ, T 119 n = 1 := reach_of_iter (by decide : f^[5] 119 = 1035) reach_1035
private theorem reach_410 : ∃ n : ℕ, T 410 n = 1 := reach_of_iter (by decide : f^[5] 410 = 119) reach_119
private theorem reach_46 : ∃ n : ℕ, T 46 n = 1 := reach_of_iter (by decide : f^[5] 46 = 410) reach_410
private theorem reach_155 : ∃ n : ℕ, T 155 n = 1 := reach_of_iter (by decide : f^[5] 155 = 46) reach_46
private theorem reach_535 : ∃ n : ℕ, T 535 n = 1 := reach_of_iter (by decide : f^[5] 535 = 155) reach_155
private theorem reach_74 : ∃ n : ℕ, T 74 n = 1 := reach_of_iter (by decide : f^[3] 74 = 535) reach_535
private theorem reach_79 : ∃ n : ℕ, T 79 n = 1 := reach_of_iter (by decide : f^[3] 79 = 19) reach_19
private theorem reach_256 : ∃ n : ℕ, T 256 n = 1 := reach_of_iter (by decide : f^[5] 256 = 74) reach_74
private theorem reach_885 : ∃ n : ℕ, T 885 n = 1 := reach_of_iter (by decide : f^[5] 885 = 256) reach_256
private theorem reach_101 : ∃ n : ℕ, T 101 n = 1 := reach_of_iter (by decide : f^[5] 101 = 885) reach_885
private theorem reach_84 : ∃ n : ℕ, T 84 n = 1 := reach_of_iter (by decide : f^[2] 84 = 101) reach_101
private theorem reach_89 : ∃ n : ℕ, T 89 n = 1 := reach_of_iter (by decide : f^[1] 89 = 535) reach_535
private theorem reach_237 : ∃ n : ℕ, T 237 n = 1 := reach_of_iter (by decide : f^[5] 237 = 69) reach_69
private theorem reach_820 : ∃ n : ℕ, T 820 n = 1 := reach_of_iter (by decide : f^[5] 820 = 237) reach_237
private theorem reach_94 : ∃ n : ℕ, T 94 n = 1 := reach_of_iter (by decide : f^[5] 94 = 820) reach_820
private theorem reach_99 : ∃ n : ℕ, T 99 n = 1 := reach_of_iter (by decide : f^[2] 99 = 119) reach_119
private theorem reach_158 : ∃ n : ℕ, T 158 n = 1 := reach_of_iter (by decide : f^[5] 158 = 46) reach_46
private theorem reach_109 : ∃ n : ℕ, T 109 n = 1 := reach_of_iter (by decide : f^[4] 109 = 158) reach_158
private theorem reach_114 : ∃ n : ℕ, T 114 n = 1 := reach_of_iter (by decide : f^[5] 114 = 33) reach_33
private theorem reach_1400 : ∃ n : ℕ, T 1400 n = 1 := reach_of_iter (by decide : f^[5] 1400 = 410) reach_410
private theorem reach_161 : ∃ n : ℕ, T 161 n = 1 := reach_of_iter (by decide : f^[5] 161 = 1400) reach_1400
private theorem reach_555 : ∃ n : ℕ, T 555 n = 1 := reach_of_iter (by decide : f^[5] 555 = 161) reach_161
private theorem reach_63 : ∃ n : ℕ, T 63 n = 1 := reach_of_iter (by decide : f^[5] 63 = 555) reach_555
private theorem reach_215 : ∃ n : ℕ, T 215 n = 1 := reach_of_iter (by decide : f^[5] 215 = 63) reach_63
private theorem reach_745 : ∃ n : ℕ, T 745 n = 1 := reach_of_iter (by decide : f^[5] 745 = 215) reach_215
private theorem reach_124 : ∃ n : ℕ, T 124 n = 1 := reach_of_iter (by decide : f^[1] 124 = 745) reach_745
private theorem reach_129 : ∃ n : ℕ, T 129 n = 1 := reach_of_iter (by decide : f^[2] 129 = 155) reach_155
private theorem reach_134 : ∃ n : ℕ, T 134 n = 1 := reach_of_iter (by decide : f^[2] 134 = 161) reach_161
private theorem reach_1455 : ∃ n : ℕ, T 1455 n = 1 := reach_of_iter (by decide : f^[5] 1455 = 14) reach_14
private theorem reach_167 : ∃ n : ℕ, T 167 n = 1 := reach_of_iter (by decide : f^[5] 167 = 1455) reach_1455
private theorem reach_139 : ∃ n : ℕ, T 139 n = 1 := reach_of_iter (by decide : f^[2] 139 = 167) reach_167
private theorem reach_1040 : ∃ n : ℕ, T 1040 n = 1 := reach_of_iter (by decide : f^[5] 1040 = 10) reach_10
private theorem reach_144 : ∃ n : ℕ, T 144 n = 1 := reach_of_iter (by decide : f^[3] 144 = 1040) reach_1040
private theorem reach_149 : ∃ n : ℕ, T 149 n = 1 := reach_of_iter (by decide : f^[4] 149 = 215) reach_215
private theorem reach_925 : ∃ n : ℕ, T 925 n = 1 := reach_of_iter (by decide : f^[5] 925 = 9) reach_9
private theorem reach_154 : ∃ n : ℕ, T 154 n = 1 := reach_of_iter (by decide : f^[1] 154 = 925) reach_925
private theorem reach_159 : ∃ n : ℕ, T 159 n = 1 := reach_of_iter (by decide : f^[5] 159 = 46) reach_46
private theorem reach_164 : ∃ n : ℕ, T 164 n = 1 := reach_of_iter (by decide : f^[4] 164 = 237) reach_237
private theorem reach_3050 : ∃ n : ℕ, T 3050 n = 1 := reach_of_iter (by decide : f^[5] 3050 = 885) reach_885
private theorem reach_352 : ∃ n : ℕ, T 352 n = 1 := reach_of_iter (by decide : f^[5] 352 = 3050) reach_3050
private theorem reach_1220 : ∃ n : ℕ, T 1220 n = 1 := reach_of_iter (by decide : f^[5] 1220 = 352) reach_352
private theorem reach_169 : ∃ n : ℕ, T 169 n = 1 := reach_of_iter (by decide : f^[3] 169 = 1220) reach_1220
private theorem reach_1900 : ∃ n : ℕ, T 1900 n = 1 := reach_of_iter (by decide : f^[5] 1900 = 555) reach_555
private theorem reach_219 : ∃ n : ℕ, T 219 n = 1 := reach_of_iter (by decide : f^[5] 219 = 1900) reach_1900
private theorem reach_755 : ∃ n : ℕ, T 755 n = 1 := reach_of_iter (by decide : f^[5] 755 = 219) reach_219
private theorem reach_2620 : ∃ n : ℕ, T 2620 n = 1 := reach_of_iter (by decide : f^[5] 2620 = 755) reach_755
private theorem reach_302 : ∃ n : ℕ, T 302 n = 1 := reach_of_iter (by decide : f^[5] 302 = 2620) reach_2620
private theorem reach_1045 : ∃ n : ℕ, T 1045 n = 1 := reach_of_iter (by decide : f^[5] 1045 = 302) reach_302
private theorem reach_174 : ∃ n : ℕ, T 174 n = 1 := reach_of_iter (by decide : f^[1] 174 = 1045) reach_1045
private theorem reach_179 : ∃ n : ℕ, T 179 n = 1 := reach_of_iter (by decide : f^[2] 179 = 215) reach_215
private theorem reach_221 : ∃ n : ℕ, T 221 n = 1 := reach_of_iter (by decide : f^[5] 221 = 64) reach_64
private theorem reach_184 : ∃ n : ℕ, T 184 n = 1 := reach_of_iter (by decide : f^[2] 184 = 221) reach_221
private theorem reach_1420 : ∃ n : ℕ, T 1420 n = 1 := reach_of_iter (by decide : f^[5] 1420 = 410) reach_410
private theorem reach_4915 : ∃ n : ℕ, T 4915 n = 1 := reach_of_iter (by decide : f^[5] 4915 = 1420) reach_1420
private theorem reach_568 : ∃ n : ℕ, T 568 n = 1 := reach_of_iter (by decide : f^[5] 568 = 4915) reach_4915
private theorem reach_1970 : ∃ n : ℕ, T 1970 n = 1 := reach_of_iter (by decide : f^[5] 1970 = 568) reach_568
private theorem reach_227 : ∃ n : ℕ, T 227 n = 1 := reach_of_iter (by decide : f^[5] 227 = 1970) reach_1970
private theorem reach_189 : ∃ n : ℕ, T 189 n = 1 := reach_of_iter (by decide : f^[2] 189 = 227) reach_227
private theorem reach_194 : ∃ n : ℕ, T 194 n = 1 := reach_of_iter (by decide : f^[3] 194 = 1400) reach_1400
private theorem reach_239 : ∃ n : ℕ, T 239 n = 1 := reach_of_iter (by decide : f^[5] 239 = 69) reach_69
private theorem reach_199 : ∃ n : ℕ, T 199 n = 1 := reach_of_iter (by decide : f^[2] 199 = 239) reach_239
private theorem reach_204 : ∃ n : ℕ, T 204 n = 1 := reach_of_iter (by decide : f^[3] 204 = 49) reach_49
private theorem reach_209 : ∃ n : ℕ, T 209 n = 1 := reach_of_iter (by decide : f^[4] 209 = 302) reach_302
private theorem reach_536 : ∃ n : ℕ, T 536 n = 1 := reach_of_iter (by decide : f^[5] 536 = 4640) reach_4640
private theorem reach_1855 : ∃ n : ℕ, T 1855 n = 1 := reach_of_iter (by decide : f^[5] 1855 = 536) reach_536
private theorem reach_214 : ∃ n : ℕ, T 214 n = 1 := reach_of_iter (by decide : f^[5] 214 = 1855) reach_1855
private theorem reach_388 : ∃ n : ℕ, T 388 n = 1 := reach_of_iter (by decide : f^[5] 388 = 112) reach_112
private theorem reach_1345 : ∃ n : ℕ, T 1345 n = 1 := reach_of_iter (by decide : f^[5] 1345 = 388) reach_388
private theorem reach_224 : ∃ n : ℕ, T 224 n = 1 := reach_of_iter (by decide : f^[1] 224 = 1345) reach_1345
private theorem reach_229 : ∃ n : ℕ, T 229 n = 1 := reach_of_iter (by decide : f^[3] 229 = 55) reach_55
private theorem reach_586 : ∃ n : ℕ, T 586 n = 1 := reach_of_iter (by decide : f^[5] 586 = 169) reach_169
private theorem reach_2030 : ∃ n : ℕ, T 2030 n = 1 := reach_of_iter (by decide : f^[5] 2030 = 586) reach_586
private theorem reach_234 : ∃ n : ℕ, T 234 n = 1 := reach_of_iter (by decide : f^[5] 234 = 2030) reach_2030
private theorem reach_244 : ∃ n : ℕ, T 244 n = 1 := reach_of_iter (by decide : f^[4] 244 = 352) reach_352
private theorem reach_249 : ∃ n : ℕ, T 249 n = 1 := reach_of_iter (by decide : f^[2] 249 = 299) reach_299
private theorem reach_254 : ∃ n : ℕ, T 254 n = 1 := reach_of_iter (by decide : f^[5] 254 = 74) reach_74
private theorem reach_777 : ∃ n : ℕ, T 777 n = 1 := reach_of_iter (by decide : f^[5] 777 = 224) reach_224
private theorem reach_2695 : ∃ n : ℕ, T 2695 n = 1 := reach_of_iter (by decide : f^[5] 2695 = 777) reach_777
private theorem reach_311 : ∃ n : ℕ, T 311 n = 1 := reach_of_iter (by decide : f^[5] 311 = 2695) reach_2695
private theorem reach_259 : ∃ n : ℕ, T 259 n = 1 := reach_of_iter (by decide : f^[2] 259 = 311) reach_311
private theorem reach_110 : ∃ n : ℕ, T 110 n = 1 := reach_of_iter (by decide : f^[5] 110 = 33) reach_33
private theorem reach_381 : ∃ n : ℕ, T 381 n = 1 := reach_of_iter (by decide : f^[5] 381 = 110) reach_110
private theorem reach_264 : ∃ n : ℕ, T 264 n = 1 := reach_of_iter (by decide : f^[4] 264 = 381) reach_381
private theorem reach_269 : ∃ n : ℕ, T 269 n = 1 := reach_of_iter (by decide : f^[4] 269 = 388) reach_388
private theorem reach_274 : ∃ n : ℕ, T 274 n = 1 := reach_of_iter (by decide : f^[5] 274 = 79) reach_79
private theorem reach_1240 : ∃ n : ℕ, T 1240 n = 1 := reach_of_iter (by decide : f^[5] 1240 = 358) reach_358
private theorem reach_142 : ∃ n : ℕ, T 142 n = 1 := reach_of_iter (by decide : f^[5] 142 = 1240) reach_1240
private theorem reach_490 : ∃ n : ℕ, T 490 n = 1 := reach_of_iter (by decide : f^[5] 490 = 142) reach_142
private theorem reach_1675 : ∃ n : ℕ, T 1675 n = 1 := reach_of_iter (by decide : f^[5] 1675 = 490) reach_490
private theorem reach_279 : ∃ n : ℕ, T 279 n = 1 := reach_of_iter (by decide : f^[1] 279 = 1675) reach_1675
private theorem reach_284 : ∃ n : ℕ, T 284 n = 1 := reach_of_iter (by decide : f^[4] 284 = 410) reach_410
private theorem reach_13425 : ∃ n : ℕ, T 13425 n = 1 := reach_of_iter (by decide : f^[5] 13425 = 129) reach_129
private theorem reach_1553 : ∃ n : ℕ, T 1553 n = 1 := reach_of_iter (by decide : f^[5] 1553 = 13425) reach_13425
private theorem reach_5390 : ∃ n : ℕ, T 5390 n = 1 := reach_of_iter (by decide : f^[5] 5390 = 1553) reach_1553
private theorem reach_18705 : ∃ n : ℕ, T 18705 n = 1 := reach_of_iter (by decide : f^[5] 18705 = 5390) reach_5390
private theorem reach_2164 : ∃ n : ℕ, T 2164 n = 1 := reach_of_iter (by decide : f^[5] 2164 = 18705) reach_18705
private theorem reach_7510 : ∃ n : ℕ, T 7510 n = 1 := reach_of_iter (by decide : f^[5] 7510 = 2164) reach_2164
private theorem reach_868 : ∃ n : ℕ, T 868 n = 1 := reach_of_iter (by decide : f^[5] 868 = 7510) reach_7510
private theorem reach_3010 : ∃ n : ℕ, T 3010 n = 1 := reach_of_iter (by decide : f^[5] 3010 = 868) reach_868
private theorem reach_347 : ∃ n : ℕ, T 347 n = 1 := reach_of_iter (by decide : f^[5] 347 = 3010) reach_3010
private theorem reach_289 : ∃ n : ℕ, T 289 n = 1 := reach_of_iter (by decide : f^[2] 289 = 347) reach_347
private theorem reach_881 : ∃ n : ℕ, T 881 n = 1 := reach_of_iter (by decide : f^[5] 881 = 254) reach_254
private theorem reach_3055 : ∃ n : ℕ, T 3055 n = 1 := reach_of_iter (by decide : f^[5] 3055 = 881) reach_881
private theorem reach_353 : ∃ n : ℕ, T 353 n = 1 := reach_of_iter (by decide : f^[5] 353 = 3055) reach_3055
private theorem reach_294 : ∃ n : ℕ, T 294 n = 1 := reach_of_iter (by decide : f^[2] 294 = 353) reach_353
private theorem reach_530 : ∃ n : ℕ, T 530 n = 1 := reach_of_iter (by decide : f^[5] 530 = 154) reach_154
private theorem reach_1825 : ∃ n : ℕ, T 1825 n = 1 := reach_of_iter (by decide : f^[5] 1825 = 530) reach_530
private theorem reach_304 : ∃ n : ℕ, T 304 n = 1 := reach_of_iter (by decide : f^[1] 304 = 1825) reach_1825
private theorem reach_309 : ∃ n : ℕ, T 309 n = 1 := reach_of_iter (by decide : f^[1] 309 = 1855) reach_1855
private theorem reach_1415 : ∃ n : ℕ, T 1415 n = 1 := reach_of_iter (by decide : f^[5] 1415 = 410) reach_410
private theorem reach_4910 : ∃ n : ℕ, T 4910 n = 1 := reach_of_iter (by decide : f^[5] 4910 = 1415) reach_1415
private theorem reach_567 : ∃ n : ℕ, T 567 n = 1 := reach_of_iter (by decide : f^[5] 567 = 4910) reach_4910
private theorem reach_1965 : ∃ n : ℕ, T 1965 n = 1 := reach_of_iter (by decide : f^[5] 1965 = 567) reach_567
private theorem reach_226 : ∃ n : ℕ, T 226 n = 1 := reach_of_iter (by decide : f^[5] 226 = 1965) reach_1965
private theorem reach_784 : ∃ n : ℕ, T 784 n = 1 := reach_of_iter (by decide : f^[5] 784 = 226) reach_226
private theorem reach_2720 : ∃ n : ℕ, T 2720 n = 1 := reach_of_iter (by decide : f^[5] 2720 = 784) reach_784
private theorem reach_314 : ∃ n : ℕ, T 314 n = 1 := reach_of_iter (by decide : f^[5] 314 = 2720) reach_2720
private theorem reach_1915 : ∃ n : ℕ, T 1915 n = 1 := reach_of_iter (by decide : f^[5] 1915 = 555) reach_555
private theorem reach_319 : ∃ n : ℕ, T 319 n = 1 := reach_of_iter (by decide : f^[1] 319 = 1915) reach_1915
private theorem reach_4855 : ∃ n : ℕ, T 4855 n = 1 := reach_of_iter (by decide : f^[5] 4855 = 1400) reach_1400
private theorem reach_561 : ∃ n : ℕ, T 561 n = 1 := reach_of_iter (by decide : f^[5] 561 = 4855) reach_4855
private theorem reach_1945 : ∃ n : ℕ, T 1945 n = 1 := reach_of_iter (by decide : f^[5] 1945 = 561) reach_561
private theorem reach_324 : ∃ n : ℕ, T 324 n = 1 := reach_of_iter (by decide : f^[1] 324 = 1945) reach_1945
private theorem reach_329 : ∃ n : ℕ, T 329 n = 1 := reach_of_iter (by decide : f^[3] 329 = 79) reach_79
private theorem reach_482 : ∃ n : ℕ, T 482 n = 1 := reach_of_iter (by decide : f^[5] 482 = 139) reach_139
private theorem reach_334 : ∃ n : ℕ, T 334 n = 1 := reach_of_iter (by decide : f^[4] 334 = 482) reach_482
private theorem reach_3525 : ∃ n : ℕ, T 3525 n = 1 := reach_of_iter (by decide : f^[5] 3525 = 34) reach_34
private theorem reach_407 : ∃ n : ℕ, T 407 n = 1 := reach_of_iter (by decide : f^[5] 407 = 3525) reach_3525
private theorem reach_339 : ∃ n : ℕ, T 339 n = 1 := reach_of_iter (by decide : f^[2] 339 = 407) reach_407
private theorem reach_3580 : ∃ n : ℕ, T 3580 n = 1 := reach_of_iter (by decide : f^[5] 3580 = 1035) reach_1035
private theorem reach_413 : ∃ n : ℕ, T 413 n = 1 := reach_of_iter (by decide : f^[5] 413 = 3580) reach_3580
private theorem reach_344 : ∃ n : ℕ, T 344 n = 1 := reach_of_iter (by decide : f^[2] 344 = 413) reach_413
private theorem reach_3020 : ∃ n : ℕ, T 3020 n = 1 := reach_of_iter (by decide : f^[5] 3020 = 29) reach_29
private theorem reach_349 : ∃ n : ℕ, T 349 n = 1 := reach_of_iter (by decide : f^[5] 349 = 3020) reach_3020
private theorem reach_354 : ∃ n : ℕ, T 354 n = 1 := reach_of_iter (by decide : f^[4] 354 = 17) reach_17
private theorem reach_359 : ∃ n : ℕ, T 359 n = 1 := reach_of_iter (by decide : f^[3] 359 = 2590) reach_2590
private theorem reach_525 : ∃ n : ℕ, T 525 n = 1 := reach_of_iter (by decide : f^[5] 525 = 160) reach_160
private theorem reach_364 : ∃ n : ℕ, T 364 n = 1 := reach_of_iter (by decide : f^[4] 364 = 525) reach_525
private theorem reach_1221 : ∃ n : ℕ, T 1221 n = 1 := reach_of_iter (by decide : f^[5] 1221 = 352) reach_352
private theorem reach_4239 : ∃ n : ℕ, T 4239 n = 1 := reach_of_iter (by decide : f^[5] 4239 = 1221) reach_1221
private theorem reach_14715 : ∃ n : ℕ, T 14715 n = 1 := reach_of_iter (by decide : f^[5] 14715 = 4239) reach_4239
private theorem reach_1702 : ∃ n : ℕ, T 1702 n = 1 := reach_of_iter (by decide : f^[5] 1702 = 14715) reach_14715
private theorem reach_5909 : ∃ n : ℕ, T 5909 n = 1 := reach_of_iter (by decide : f^[5] 5909 = 1702) reach_1702
private theorem reach_20515 : ∃ n : ℕ, T 20515 n = 1 := reach_of_iter (by decide : f^[5] 20515 = 5909) reach_5909
private theorem reach_2374 : ∃ n : ℕ, T 2374 n = 1 := reach_of_iter (by decide : f^[5] 2374 = 20515) reach_20515
private theorem reach_8240 : ∃ n : ℕ, T 8240 n = 1 := reach_of_iter (by decide : f^[5] 8240 = 2374) reach_2374
private theorem reach_953 : ∃ n : ℕ, T 953 n = 1 := reach_of_iter (by decide : f^[5] 953 = 8240) reach_8240
private theorem reach_3308 : ∃ n : ℕ, T 3308 n = 1 := reach_of_iter (by decide : f^[5] 3308 = 953) reach_953
private theorem reach_11480 : ∃ n : ℕ, T 11480 n = 1 := reach_of_iter (by decide : f^[5] 11480 = 3308) reach_3308
private theorem reach_1328 : ∃ n : ℕ, T 1328 n = 1 := reach_of_iter (by decide : f^[5] 1328 = 11480) reach_11480
private theorem reach_4605 : ∃ n : ℕ, T 4605 n = 1 := reach_of_iter (by decide : f^[5] 4605 = 1328) reach_1328
private theorem reach_532 : ∃ n : ℕ, T 532 n = 1 := reach_of_iter (by decide : f^[5] 532 = 4605) reach_4605
private theorem reach_369 : ∃ n : ℕ, T 369 n = 1 := reach_of_iter (by decide : f^[4] 369 = 532) reach_532
private theorem reach_374 : ∃ n : ℕ, T 374 n = 1 := reach_of_iter (by decide : f^[3] 374 = 2695) reach_2695
private theorem reach_379 : ∃ n : ℕ, T 379 n = 1 := reach_of_iter (by decide : f^[5] 379 = 110) reach_110
private theorem reach_554 : ∃ n : ℕ, T 554 n = 1 := reach_of_iter (by decide : f^[5] 554 = 160) reach_160
private theorem reach_384 : ∃ n : ℕ, T 384 n = 1 := reach_of_iter (by decide : f^[4] 384 = 554) reach_554
private theorem reach_389 : ∃ n : ℕ, T 389 n = 1 := reach_of_iter (by decide : f^[4] 389 = 561) reach_561
private theorem reach_394 : ∃ n : ℕ, T 394 n = 1 := reach_of_iter (by decide : f^[4] 394 = 568) reach_568
private theorem reach_399 : ∃ n : ℕ, T 399 n = 1 := reach_of_iter (by decide : f^[5] 399 = 115) reach_115
private theorem reach_117 : ∃ n : ℕ, T 117 n = 1 := reach_of_iter (by decide : f^[5] 117 = 34) reach_34
private theorem reach_404 : ∃ n : ℕ, T 404 n = 1 := reach_of_iter (by decide : f^[5] 404 = 117) reach_117
private theorem reach_491 : ∃ n : ℕ, T 491 n = 1 := reach_of_iter (by decide : f^[5] 491 = 142) reach_142
private theorem reach_409 : ∃ n : ℕ, T 409 n = 1 := reach_of_iter (by decide : f^[2] 409 = 491) reach_491
private theorem reach_497 : ∃ n : ℕ, T 497 n = 1 := reach_of_iter (by decide : f^[5] 497 = 4305) reach_4305
private theorem reach_414 : ∃ n : ℕ, T 414 n = 1 := reach_of_iter (by decide : f^[2] 414 = 497) reach_497
private theorem reach_419 : ∃ n : ℕ, T 419 n = 1 := reach_of_iter (by decide : f^[3] 419 = 3020) reach_3020
private theorem reach_424 : ∃ n : ℕ, T 424 n = 1 := reach_of_iter (by decide : f^[3] 424 = 3055) reach_3055
private theorem reach_429 : ∃ n : ℕ, T 429 n = 1 := reach_of_iter (by decide : f^[5] 429 = 124) reach_124
private theorem reach_375 : ∃ n : ℕ, T 375 n = 1 := reach_of_iter (by decide : f^[5] 375 = 4) reach_4
private theorem reach_1301 : ∃ n : ℕ, T 1301 n = 1 := reach_of_iter (by decide : f^[5] 1301 = 375) reach_375
private theorem reach_4515 : ∃ n : ℕ, T 4515 n = 1 := reach_of_iter (by decide : f^[5] 4515 = 1301) reach_1301
private theorem reach_521 : ∃ n : ℕ, T 521 n = 1 := reach_of_iter (by decide : f^[5] 521 = 4515) reach_4515
private theorem reach_434 : ∃ n : ℕ, T 434 n = 1 := reach_of_iter (by decide : f^[2] 434 = 521) reach_521
private theorem reach_152 : ∃ n : ℕ, T 152 n = 1 := reach_of_iter (by decide : f^[5] 152 = 44) reach_44
private theorem reach_527 : ∃ n : ℕ, T 527 n = 1 := reach_of_iter (by decide : f^[5] 527 = 152) reach_152
private theorem reach_439 : ∃ n : ℕ, T 439 n = 1 := reach_of_iter (by decide : f^[2] 439 = 527) reach_527
private theorem reach_533 : ∃ n : ℕ, T 533 n = 1 := reach_of_iter (by decide : f^[5] 533 = 154) reach_154
private theorem reach_444 : ∃ n : ℕ, T 444 n = 1 := reach_of_iter (by decide : f^[2] 444 = 533) reach_533
private theorem reach_449 : ∃ n : ℕ, T 449 n = 1 := reach_of_iter (by decide : f^[1] 449 = 2695) reach_2695
private theorem reach_454 : ∃ n : ℕ, T 454 n = 1 := reach_of_iter (by decide : f^[3] 454 = 109) reach_109
private theorem reach_551 : ∃ n : ℕ, T 551 n = 1 := reach_of_iter (by decide : f^[5] 551 = 159) reach_159
private theorem reach_459 : ∃ n : ℕ, T 459 n = 1 := reach_of_iter (by decide : f^[2] 459 = 551) reach_551
private theorem reach_464 : ∃ n : ℕ, T 464 n = 1 := reach_of_iter (by decide : f^[3] 464 = 3345) reach_3345
private theorem reach_4060 : ∃ n : ℕ, T 4060 n = 1 := reach_of_iter (by decide : f^[5] 4060 = 39) reach_39
private theorem reach_469 : ∃ n : ℕ, T 469 n = 1 := reach_of_iter (by decide : f^[5] 469 = 4060) reach_4060
private theorem reach_2845 : ∃ n : ℕ, T 2845 n = 1 := reach_of_iter (by decide : f^[5] 2845 = 820) reach_820
private theorem reach_474 : ∃ n : ℕ, T 474 n = 1 := reach_of_iter (by decide : f^[1] 474 = 2845) reach_2845
private theorem reach_479 : ∃ n : ℕ, T 479 n = 1 := reach_of_iter (by decide : f^[3] 479 = 115) reach_115
private theorem reach_1450 : ∃ n : ℕ, T 1450 n = 1 := reach_of_iter (by decide : f^[5] 1450 = 14) reach_14
private theorem reach_5030 : ∃ n : ℕ, T 5030 n = 1 := reach_of_iter (by decide : f^[5] 5030 = 1450) reach_1450
private theorem reach_581 : ∃ n : ℕ, T 581 n = 1 := reach_of_iter (by decide : f^[5] 581 = 5030) reach_5030
private theorem reach_484 : ∃ n : ℕ, T 484 n = 1 := reach_of_iter (by decide : f^[2] 484 = 581) reach_581
private theorem reach_489 : ∃ n : ℕ, T 489 n = 1 := reach_of_iter (by decide : f^[3] 489 = 3525) reach_3525
private theorem reach_4275 : ∃ n : ℕ, T 4275 n = 1 := reach_of_iter (by decide : f^[5] 4275 = 1240) reach_1240
private theorem reach_494 : ∃ n : ℕ, T 494 n = 1 := reach_of_iter (by decide : f^[5] 494 = 4275) reach_4275
private theorem reach_5908 : ∃ n : ℕ, T 5908 n = 1 := reach_of_iter (by decide : f^[5] 5908 = 1702) reach_1702
private theorem reach_20510 : ∃ n : ℕ, T 20510 n = 1 := reach_of_iter (by decide : f^[5] 20510 = 5908) reach_5908
private theorem reach_2373 : ∃ n : ℕ, T 2373 n = 1 := reach_of_iter (by decide : f^[5] 2373 = 20510) reach_20510
private theorem reach_8235 : ∃ n : ℕ, T 8235 n = 1 := reach_of_iter (by decide : f^[5] 8235 = 2373) reach_2373
private theorem reach_952 : ∃ n : ℕ, T 952 n = 1 := reach_of_iter (by decide : f^[5] 952 = 8235) reach_8235
private theorem reach_3304 : ∃ n : ℕ, T 3304 n = 1 := reach_of_iter (by decide : f^[5] 3304 = 952) reach_952
private theorem reach_11470 : ∃ n : ℕ, T 11470 n = 1 := reach_of_iter (by decide : f^[5] 11470 = 3304) reach_3304
private theorem reach_39812 : ∃ n : ℕ, T 39812 n = 1 := reach_of_iter (by decide : f^[5] 39812 = 11470) reach_11470
private theorem reach_138230 : ∃ n : ℕ, T 138230 n = 1 := reach_of_iter (by decide : f^[5] 138230 = 39812) reach_39812
private theorem reach_15998 : ∃ n : ℕ, T 15998 n = 1 := reach_of_iter (by decide : f^[5] 15998 = 138230) reach_138230
private theorem reach_55545 : ∃ n : ℕ, T 55545 n = 1 := reach_of_iter (by decide : f^[5] 55545 = 15998) reach_15998
private theorem reach_6428 : ∃ n : ℕ, T 6428 n = 1 := reach_of_iter (by decide : f^[5] 6428 = 55545) reach_55545
private theorem reach_22315 : ∃ n : ℕ, T 22315 n = 1 := reach_of_iter (by decide : f^[5] 22315 = 6428) reach_6428
private theorem reach_2582 : ∃ n : ℕ, T 2582 n = 1 := reach_of_iter (by decide : f^[5] 2582 = 22315) reach_22315
private theorem reach_8960 : ∃ n : ℕ, T 8960 n = 1 := reach_of_iter (by decide : f^[5] 8960 = 2582) reach_2582
private theorem reach_1036 : ∃ n : ℕ, T 1036 n = 1 := reach_of_iter (by decide : f^[5] 1036 = 8960) reach_8960
private theorem reach_3595 : ∃ n : ℕ, T 3595 n = 1 := reach_of_iter (by decide : f^[5] 3595 = 1036) reach_1036
private theorem reach_499 : ∃ n : ℕ, T 499 n = 1 := reach_of_iter (by decide : f^[3] 499 = 3595) reach_3595
private theorem reach_1275 : ∃ n : ℕ, T 1275 n = 1 := reach_of_iter (by decide : f^[5] 1275 = 375) reach_375
private theorem reach_146 : ∃ n : ℕ, T 146 n = 1 := reach_of_iter (by decide : f^[5] 146 = 1275) reach_1275
private theorem reach_504 : ∃ n : ℕ, T 504 n = 1 := reach_of_iter (by decide : f^[5] 504 = 146) reach_146
private theorem reach_509 : ∃ n : ℕ, T 509 n = 1 := reach_of_iter (by decide : f^[1] 509 = 3055) reach_3055
private theorem reach_741 : ∃ n : ℕ, T 741 n = 1 := reach_of_iter (by decide : f^[5] 741 = 214) reach_214
private theorem reach_514 : ∃ n : ℕ, T 514 n = 1 := reach_of_iter (by decide : f^[4] 514 = 741) reach_741
private theorem reach_623 : ∃ n : ℕ, T 623 n = 1 := reach_of_iter (by decide : f^[5] 623 = 5390) reach_5390
private theorem reach_519 : ∃ n : ℕ, T 519 n = 1 := reach_of_iter (by decide : f^[2] 519 = 623) reach_623
private theorem reach_524 : ∃ n : ℕ, T 524 n = 1 := reach_of_iter (by decide : f^[4] 524 = 755) reach_755
private theorem reach_635 : ∃ n : ℕ, T 635 n = 1 := reach_of_iter (by decide : f^[5] 635 = 184) reach_184
private theorem reach_529 : ∃ n : ℕ, T 529 n = 1 := reach_of_iter (by decide : f^[2] 529 = 635) reach_635
private theorem reach_534 : ∃ n : ℕ, T 534 n = 1 := reach_of_iter (by decide : f^[5] 534 = 154) reach_154
private theorem reach_539 : ∃ n : ℕ, T 539 n = 1 := reach_of_iter (by decide : f^[4] 539 = 777) reach_777
private theorem reach_544 : ∃ n : ℕ, T 544 n = 1 := reach_of_iter (by decide : f^[4] 544 = 784) reach_784
private theorem reach_4750 : ∃ n : ℕ, T 4750 n = 1 := reach_of_iter (by decide : f^[5] 4750 = 46) reach_46
private theorem reach_549 : ∃ n : ℕ, T 549 n = 1 := reach_of_iter (by decide : f^[5] 549 = 4750) reach_4750
private theorem reach_968 : ∃ n : ℕ, T 968 n = 1 := reach_of_iter (by decide : f^[5] 968 = 279) reach_279
private theorem reach_3355 : ∃ n : ℕ, T 3355 n = 1 := reach_of_iter (by decide : f^[5] 3355 = 968) reach_968
private theorem reach_559 : ∃ n : ℕ, T 559 n = 1 := reach_of_iter (by decide : f^[1] 559 = 3355) reach_3355
private theorem reach_3628 : ∃ n : ℕ, T 3628 n = 1 := reach_of_iter (by decide : f^[5] 3628 = 1045) reach_1045
private theorem reach_12595 : ∃ n : ℕ, T 12595 n = 1 := reach_of_iter (by decide : f^[5] 12595 = 3628) reach_3628
private theorem reach_1457 : ∃ n : ℕ, T 1457 n = 1 := reach_of_iter (by decide : f^[5] 1457 = 12595) reach_12595
private theorem reach_5055 : ∃ n : ℕ, T 5055 n = 1 := reach_of_iter (by decide : f^[5] 5055 = 1457) reach_1457
private theorem reach_584 : ∃ n : ℕ, T 584 n = 1 := reach_of_iter (by decide : f^[5] 584 = 5055) reach_5055
private theorem reach_2027 : ∃ n : ℕ, T 2027 n = 1 := reach_of_iter (by decide : f^[5] 2027 = 584) reach_584
private theorem reach_7035 : ∃ n : ℕ, T 7035 n = 1 := reach_of_iter (by decide : f^[5] 7035 = 2027) reach_2027
private theorem reach_813 : ∃ n : ℕ, T 813 n = 1 := reach_of_iter (by decide : f^[5] 813 = 7035) reach_7035
private theorem reach_564 : ∃ n : ℕ, T 564 n = 1 := reach_of_iter (by decide : f^[4] 564 = 813) reach_813
private theorem reach_569 : ∃ n : ℕ, T 569 n = 1 := reach_of_iter (by decide : f^[4] 569 = 820) reach_820
private theorem reach_10310 : ∃ n : ℕ, T 10310 n = 1 := reach_of_iter (by decide : f^[5] 10310 = 99) reach_99
private theorem reach_1192 : ∃ n : ℕ, T 1192 n = 1 := reach_of_iter (by decide : f^[5] 1192 = 10310) reach_10310
private theorem reach_4135 : ∃ n : ℕ, T 4135 n = 1 := reach_of_iter (by decide : f^[5] 4135 = 1192) reach_1192
private theorem reach_574 : ∃ n : ℕ, T 574 n = 1 := reach_of_iter (by decide : f^[3] 574 = 4135) reach_4135
private theorem reach_579 : ∃ n : ℕ, T 579 n = 1 := reach_of_iter (by decide : f^[3] 579 = 139) reach_139
private theorem reach_10575 : ∃ n : ℕ, T 10575 n = 1 := reach_of_iter (by decide : f^[5] 10575 = 3050) reach_3050
private theorem reach_1223 : ∃ n : ℕ, T 1223 n = 1 := reach_of_iter (by decide : f^[5] 1223 = 10575) reach_10575
private theorem reach_4245 : ∃ n : ℕ, T 4245 n = 1 := reach_of_iter (by decide : f^[5] 4245 = 1223) reach_1223
private theorem reach_589 : ∃ n : ℕ, T 589 n = 1 := reach_of_iter (by decide : f^[3] 589 = 4245) reach_4245
private theorem reach_55100 : ∃ n : ℕ, T 55100 n = 1 := reach_of_iter (by decide : f^[5] 55100 = 529) reach_529
private theorem reach_6376 : ∃ n : ℕ, T 6376 n = 1 := reach_of_iter (by decide : f^[5] 6376 = 55100) reach_55100
private theorem reach_22135 : ∃ n : ℕ, T 22135 n = 1 := reach_of_iter (by decide : f^[5] 22135 = 6376) reach_6376
private theorem reach_2561 : ∃ n : ℕ, T 2561 n = 1 := reach_of_iter (by decide : f^[5] 2561 = 22135) reach_22135
private theorem reach_8890 : ∃ n : ℕ, T 8890 n = 1 := reach_of_iter (by decide : f^[5] 8890 = 2561) reach_2561
private theorem reach_1028 : ∃ n : ℕ, T 1028 n = 1 := reach_of_iter (by decide : f^[5] 1028 = 8890) reach_8890
private theorem reach_3565 : ∃ n : ℕ, T 3565 n = 1 := reach_of_iter (by decide : f^[5] 3565 = 1028) reach_1028
private theorem reach_594 : ∃ n : ℕ, T 594 n = 1 := reach_of_iter (by decide : f^[1] 594 = 3565) reach_3565
private theorem reach_599 : ∃ n : ℕ, T 599 n = 1 := reach_of_iter (by decide : f^[1] 599 = 3595) reach_3595
private theorem reach_604 : ∃ n : ℕ, T 604 n = 1 := reach_of_iter (by decide : f^[4] 604 = 29) reach_29
private theorem reach_1054 : ∃ n : ℕ, T 1054 n = 1 := reach_of_iter (by decide : f^[5] 1054 = 304) reach_304
private theorem reach_3655 : ∃ n : ℕ, T 3655 n = 1 := reach_of_iter (by decide : f^[5] 3655 = 1054) reach_1054
private theorem reach_609 : ∃ n : ℕ, T 609 n = 1 := reach_of_iter (by decide : f^[1] 609 = 3655) reach_3655
private theorem reach_614 : ∃ n : ℕ, T 614 n = 1 := reach_of_iter (by decide : f^[4] 614 = 885) reach_885
private theorem reach_28580 : ∃ n : ℕ, T 28580 n = 1 := reach_of_iter (by decide : f^[5] 28580 = 8235) reach_8235
private theorem reach_3307 : ∃ n : ℕ, T 3307 n = 1 := reach_of_iter (by decide : f^[5] 3307 = 28580) reach_28580
private theorem reach_11482 : ∃ n : ℕ, T 11482 n = 1 := reach_of_iter (by decide : f^[5] 11482 = 3307) reach_3307
private theorem reach_39865 : ∃ n : ℕ, T 39865 n = 1 := reach_of_iter (by decide : f^[5] 39865 = 11482) reach_11482
private theorem reach_4613 : ∃ n : ℕ, T 4613 n = 1 := reach_of_iter (by decide : f^[5] 4613 = 39865) reach_39865
private theorem reach_16015 : ∃ n : ℕ, T 16015 n = 1 := reach_of_iter (by decide : f^[5] 16015 = 4613) reach_4613
private theorem reach_1853 : ∃ n : ℕ, T 1853 n = 1 := reach_of_iter (by decide : f^[5] 1853 = 16015) reach_16015
private theorem reach_6430 : ∃ n : ℕ, T 6430 n = 1 := reach_of_iter (by decide : f^[5] 6430 = 1853) reach_1853
private theorem reach_743 : ∃ n : ℕ, T 743 n = 1 := reach_of_iter (by decide : f^[5] 743 = 6430) reach_6430
private theorem reach_619 : ∃ n : ℕ, T 619 n = 1 := reach_of_iter (by decide : f^[2] 619 = 743) reach_743
private theorem reach_899 : ∃ n : ℕ, T 899 n = 1 := reach_of_iter (by decide : f^[5] 899 = 259) reach_259
private theorem reach_624 : ∃ n : ℕ, T 624 n = 1 := reach_of_iter (by decide : f^[4] 624 = 899) reach_899
private theorem reach_629 : ∃ n : ℕ, T 629 n = 1 := reach_of_iter (by decide : f^[2] 629 = 755) reach_755
private theorem reach_24400 : ∃ n : ℕ, T 24400 n = 1 := reach_of_iter (by decide : f^[5] 24400 = 7035) reach_7035
private theorem reach_84705 : ∃ n : ℕ, T 84705 n = 1 := reach_of_iter (by decide : f^[5] 84705 = 24400) reach_24400
private theorem reach_9803 : ∃ n : ℕ, T 9803 n = 1 := reach_of_iter (by decide : f^[5] 9803 = 84705) reach_84705
private theorem reach_34035 : ∃ n : ℕ, T 34035 n = 1 := reach_of_iter (by decide : f^[5] 34035 = 9803) reach_9803
private theorem reach_3938 : ∃ n : ℕ, T 3938 n = 1 := reach_of_iter (by decide : f^[5] 3938 = 34035) reach_34035
private theorem reach_13670 : ∃ n : ℕ, T 13670 n = 1 := reach_of_iter (by decide : f^[5] 13670 = 3938) reach_3938
private theorem reach_1581 : ∃ n : ℕ, T 1581 n = 1 := reach_of_iter (by decide : f^[5] 1581 = 13670) reach_13670
private theorem reach_5485 : ∃ n : ℕ, T 5485 n = 1 := reach_of_iter (by decide : f^[5] 5485 = 1581) reach_1581
private theorem reach_634 : ∃ n : ℕ, T 634 n = 1 := reach_of_iter (by decide : f^[5] 634 = 5485) reach_5485
private theorem reach_639 : ∃ n : ℕ, T 639 n = 1 := reach_of_iter (by decide : f^[3] 639 = 4605) reach_4605
private theorem reach_644 : ∃ n : ℕ, T 644 n = 1 := reach_of_iter (by decide : f^[3] 644 = 4640) reach_4640
private theorem reach_935 : ∃ n : ℕ, T 935 n = 1 := reach_of_iter (by decide : f^[5] 935 = 9) reach_9
private theorem reach_649 : ∃ n : ℕ, T 649 n = 1 := reach_of_iter (by decide : f^[4] 649 = 935) reach_935
private theorem reach_654 : ∃ n : ℕ, T 654 n = 1 := reach_of_iter (by decide : f^[5] 654 = 189) reach_189
private theorem reach_659 : ∃ n : ℕ, T 659 n = 1 := reach_of_iter (by decide : f^[3] 659 = 4750) reach_4750
private theorem reach_1990 : ∃ n : ℕ, T 1990 n = 1 := reach_of_iter (by decide : f^[5] 1990 = 574) reach_574
private theorem reach_6895 : ∃ n : ℕ, T 6895 n = 1 := reach_of_iter (by decide : f^[5] 6895 = 1990) reach_1990
private theorem reach_797 : ∃ n : ℕ, T 797 n = 1 := reach_of_iter (by decide : f^[5] 797 = 6895) reach_6895
private theorem reach_664 : ∃ n : ℕ, T 664 n = 1 := reach_of_iter (by decide : f^[2] 664 = 797) reach_797
private theorem reach_669 : ∃ n : ℕ, T 669 n = 1 := reach_of_iter (by decide : f^[4] 669 = 964) reach_964
private theorem reach_674 : ∃ n : ℕ, T 674 n = 1 := reach_of_iter (by decide : f^[3] 674 = 4855) reach_4855
private theorem reach_163 : ∃ n : ℕ, T 163 n = 1 := reach_of_iter (by decide : f^[5] 163 = 1420) reach_1420
private theorem reach_679 : ∃ n : ℕ, T 679 n = 1 := reach_of_iter (by decide : f^[3] 679 = 163) reach_163
private theorem reach_14750 : ∃ n : ℕ, T 14750 n = 1 := reach_of_iter (by decide : f^[5] 14750 = 142) reach_142
private theorem reach_1706 : ∃ n : ℕ, T 1706 n = 1 := reach_of_iter (by decide : f^[5] 1706 = 14750) reach_14750
private theorem reach_5920 : ∃ n : ℕ, T 5920 n = 1 := reach_of_iter (by decide : f^[5] 5920 = 1706) reach_1706
private theorem reach_684 : ∃ n : ℕ, T 684 n = 1 := reach_of_iter (by decide : f^[5] 684 = 5920) reach_5920
private theorem reach_689 : ∃ n : ℕ, T 689 n = 1 := reach_of_iter (by decide : f^[1] 689 = 4135) reach_4135
private theorem reach_1000 : ∃ n : ℕ, T 1000 n = 1 := reach_of_iter (by decide : f^[5] 1000 = 10) reach_10
private theorem reach_694 : ∃ n : ℕ, T 694 n = 1 := reach_of_iter (by decide : f^[4] 694 = 1000) reach_1000
private theorem reach_10825 : ∃ n : ℕ, T 10825 n = 1 := reach_of_iter (by decide : f^[5] 10825 = 104) reach_104
private theorem reach_1252 : ∃ n : ℕ, T 1252 n = 1 := reach_of_iter (by decide : f^[5] 1252 = 10825) reach_10825
private theorem reach_4345 : ∃ n : ℕ, T 4345 n = 1 := reach_of_iter (by decide : f^[5] 4345 = 1252) reach_1252
private theorem reach_502 : ∃ n : ℕ, T 502 n = 1 := reach_of_iter (by decide : f^[5] 502 = 4345) reach_4345
private theorem reach_1742 : ∃ n : ℕ, T 1742 n = 1 := reach_of_iter (by decide : f^[5] 1742 = 502) reach_502
private theorem reach_6045 : ∃ n : ℕ, T 6045 n = 1 := reach_of_iter (by decide : f^[5] 6045 = 1742) reach_1742
private theorem reach_699 : ∃ n : ℕ, T 699 n = 1 := reach_of_iter (by decide : f^[5] 699 = 6045) reach_6045
private theorem reach_704 : ∃ n : ℕ, T 704 n = 1 := reach_of_iter (by decide : f^[3] 704 = 169) reach_169
private theorem reach_22750 : ∃ n : ℕ, T 22750 n = 1 := reach_of_iter (by decide : f^[5] 22750 = 219) reach_219
private theorem reach_2632 : ∃ n : ℕ, T 2632 n = 1 := reach_of_iter (by decide : f^[5] 2632 = 22750) reach_22750
private theorem reach_9135 : ∃ n : ℕ, T 9135 n = 1 := reach_of_iter (by decide : f^[5] 9135 = 2632) reach_2632
private theorem reach_31705 : ∃ n : ℕ, T 31705 n = 1 := reach_of_iter (by decide : f^[5] 31705 = 9135) reach_9135
private theorem reach_3669 : ∃ n : ℕ, T 3669 n = 1 := reach_of_iter (by decide : f^[5] 3669 = 31705) reach_31705
private theorem reach_12735 : ∃ n : ℕ, T 12735 n = 1 := reach_of_iter (by decide : f^[5] 12735 = 3669) reach_3669
private theorem reach_1473 : ∃ n : ℕ, T 1473 n = 1 := reach_of_iter (by decide : f^[5] 1473 = 12735) reach_12735
private theorem reach_5110 : ∃ n : ℕ, T 5110 n = 1 := reach_of_iter (by decide : f^[5] 5110 = 1473) reach_1473
private theorem reach_709 : ∃ n : ℕ, T 709 n = 1 := reach_of_iter (by decide : f^[3] 709 = 5110) reach_5110
private theorem reach_1485 : ∃ n : ℕ, T 1485 n = 1 := reach_of_iter (by decide : f^[5] 1485 = 429) reach_429
private theorem reach_5145 : ∃ n : ℕ, T 5145 n = 1 := reach_of_iter (by decide : f^[5] 5145 = 1485) reach_1485
private theorem reach_714 : ∃ n : ℕ, T 714 n = 1 := reach_of_iter (by decide : f^[3] 714 = 5145) reach_5145
private theorem reach_719 : ∃ n : ℕ, T 719 n = 1 := reach_of_iter (by decide : f^[4] 719 = 1036) reach_1036
private theorem reach_724 : ∃ n : ℕ, T 724 n = 1 := reach_of_iter (by decide : f^[1] 724 = 4345) reach_4345
private theorem reach_875 : ∃ n : ℕ, T 875 n = 1 := reach_of_iter (by decide : f^[5] 875 = 9) reach_9
private theorem reach_729 : ∃ n : ℕ, T 729 n = 1 := reach_of_iter (by decide : f^[2] 729 = 875) reach_875
private theorem reach_734 : ∃ n : ℕ, T 734 n = 1 := reach_of_iter (by decide : f^[2] 734 = 881) reach_881
private theorem reach_887 : ∃ n : ℕ, T 887 n = 1 := reach_of_iter (by decide : f^[5] 887 = 256) reach_256
private theorem reach_739 : ∃ n : ℕ, T 739 n = 1 := reach_of_iter (by decide : f^[2] 739 = 887) reach_887
private theorem reach_1072 : ∃ n : ℕ, T 1072 n = 1 := reach_of_iter (by decide : f^[5] 1072 = 309) reach_309
private theorem reach_744 : ∃ n : ℕ, T 744 n = 1 := reach_of_iter (by decide : f^[4] 744 = 1072) reach_1072
private theorem reach_749 : ∃ n : ℕ, T 749 n = 1 := reach_of_iter (by decide : f^[2] 749 = 899) reach_899
private theorem block_0_24 (q : ℕ) (hlo : 0 ≤ q) (hhi : q ≤ 24) :
    ∃ n : ℕ, T (5 * q + 4) n = 1 := by
  interval_cases q
  · exact reach_4
  · exact reach_9
  · exact reach_14
  · exact reach_19
  · exact reach_24
  · exact reach_29
  · exact reach_34
  · exact reach_39
  · exact reach_44
  · exact reach_49
  · exact reach_54
  · exact reach_59
  · exact reach_64
  · exact reach_69
  · exact reach_74
  · exact reach_79
  · exact reach_84
  · exact reach_89
  · exact reach_94
  · exact reach_99
  · exact reach_104
  · exact reach_109
  · exact reach_114
  · exact reach_119
  · exact reach_124
private theorem block_25_49 (q : ℕ) (hlo : 25 ≤ q) (hhi : q ≤ 49) :
    ∃ n : ℕ, T (5 * q + 4) n = 1 := by
  interval_cases q
  · exact reach_129
  · exact reach_134
  · exact reach_139
  · exact reach_144
  · exact reach_149
  · exact reach_154
  · exact reach_159
  · exact reach_164
  · exact reach_169
  · exact reach_174
  · exact reach_179
  · exact reach_184
  · exact reach_189
  · exact reach_194
  · exact reach_199
  · exact reach_204
  · exact reach_209
  · exact reach_214
  · exact reach_219
  · exact reach_224
  · exact reach_229
  · exact reach_234
  · exact reach_239
  · exact reach_244
  · exact reach_249
private theorem block_50_74 (q : ℕ) (hlo : 50 ≤ q) (hhi : q ≤ 74) :
    ∃ n : ℕ, T (5 * q + 4) n = 1 := by
  interval_cases q
  · exact reach_254
  · exact reach_259
  · exact reach_264
  · exact reach_269
  · exact reach_274
  · exact reach_279
  · exact reach_284
  · exact reach_289
  · exact reach_294
  · exact reach_299
  · exact reach_304
  · exact reach_309
  · exact reach_314
  · exact reach_319
  · exact reach_324
  · exact reach_329
  · exact reach_334
  · exact reach_339
  · exact reach_344
  · exact reach_349
  · exact reach_354
  · exact reach_359
  · exact reach_364
  · exact reach_369
  · exact reach_374
private theorem block_75_99 (q : ℕ) (hlo : 75 ≤ q) (hhi : q ≤ 99) :
    ∃ n : ℕ, T (5 * q + 4) n = 1 := by
  interval_cases q
  · exact reach_379
  · exact reach_384
  · exact reach_389
  · exact reach_394
  · exact reach_399
  · exact reach_404
  · exact reach_409
  · exact reach_414
  · exact reach_419
  · exact reach_424
  · exact reach_429
  · exact reach_434
  · exact reach_439
  · exact reach_444
  · exact reach_449
  · exact reach_454
  · exact reach_459
  · exact reach_464
  · exact reach_469
  · exact reach_474
  · exact reach_479
  · exact reach_484
  · exact reach_489
  · exact reach_494
  · exact reach_499
private theorem block_100_124 (q : ℕ) (hlo : 100 ≤ q) (hhi : q ≤ 124) :
    ∃ n : ℕ, T (5 * q + 4) n = 1 := by
  interval_cases q
  · exact reach_504
  · exact reach_509
  · exact reach_514
  · exact reach_519
  · exact reach_524
  · exact reach_529
  · exact reach_534
  · exact reach_539
  · exact reach_544
  · exact reach_549
  · exact reach_554
  · exact reach_559
  · exact reach_564
  · exact reach_569
  · exact reach_574
  · exact reach_579
  · exact reach_584
  · exact reach_589
  · exact reach_594
  · exact reach_599
  · exact reach_604
  · exact reach_609
  · exact reach_614
  · exact reach_619
  · exact reach_624
private theorem block_125_149 (q : ℕ) (hlo : 125 ≤ q) (hhi : q ≤ 149) :
    ∃ n : ℕ, T (5 * q + 4) n = 1 := by
  interval_cases q
  · exact reach_629
  · exact reach_634
  · exact reach_639
  · exact reach_644
  · exact reach_649
  · exact reach_654
  · exact reach_659
  · exact reach_664
  · exact reach_669
  · exact reach_674
  · exact reach_679
  · exact reach_684
  · exact reach_689
  · exact reach_694
  · exact reach_699
  · exact reach_704
  · exact reach_709
  · exact reach_714
  · exact reach_719
  · exact reach_724
  · exact reach_729
  · exact reach_734
  · exact reach_739
  · exact reach_744
  · exact reach_749
private theorem reach_of_le (m : ℕ) (hm : m ≤ 750) (hmod : m % 5 = 4) :
    ∃ n : ℕ, T m n = 1 := by
  have hmq : m = 5 * (m / 5) + 4 := by omega
  rw [hmq]
  set q := m / 5
  have hq : q ≤ 149 := by omega
  rcases Nat.lt_or_ge q 25 with h | h
  · exact block_0_24 q (by omega) (Nat.lt_succ_iff.mp h)
  rcases Nat.lt_or_ge q 50 with h | h
  · exact block_25_49 q (by omega) (Nat.lt_succ_iff.mp h)
  rcases Nat.lt_or_ge q 75 with h | h
  · exact block_50_74 q (by omega) (Nat.lt_succ_iff.mp h)
  rcases Nat.lt_or_ge q 100 with h | h
  · exact block_75_99 q (by omega) (Nat.lt_succ_iff.mp h)
  rcases Nat.lt_or_ge q 125 with h | h
  · exact block_100_124 q (by omega) (Nat.lt_succ_iff.mp h)
  exact block_125_149 q (by omega) hq

def H1 : Prop := ∀ m : ℕ, 1 ≤ m → m ≤ 750 → m % 5 = 4 → ∃ n : ℕ, T m n = 1
def H2 : Prop := ∀ m : ℕ, 750 < m → m % 5 = 4 → ∃ n : ℕ, T m n = 1

theorem H1_holds : H1 := by
  intro m _ hm hmod
  exact reach_of_le m hm hmod

theorem main : H1 → H2 → OMA.R_oeis_a331272_R1.H4 := by
  intro h1 h2 m hm hmod
  rcases Nat.lt_or_ge 750 m with h | h
  · exact h2 m h hmod
  · exact h1 m hm h hmod

end OMA.R_oeis_a331272_R1_H4_R1
