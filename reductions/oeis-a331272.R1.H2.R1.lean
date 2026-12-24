import OMAReductions.R_oeis_a331272_R1
import Mathlib

/-! Threshold split for H2 of oeis-a331272.R1 at m = 750.
    Proves all 150 cases with 1 ≤ m ≤ 750 and m % 5 = 2. -/

namespace OMA.R_oeis_a331272_R1_H2_R1

open OMA.S_oeis_a331272

private lemma reach_of_iter {a b k : ℕ} (h1 : f^[k] a = b) (h2 : ∃ n : ℕ, T b n = 1) :
    ∃ n : ℕ, T a n = 1 := by
  rcases h2 with ⟨n, hn⟩
  exact ⟨n + k, by unfold T at hn ⊢; rw [Function.iterate_add_apply, h1]; exact hn⟩

private theorem reach_1 : ∃ n : ℕ, T 1 n = 1 := ⟨0, rfl⟩
private theorem reach_3 : ∃ n : ℕ, T 3 n = 1 := reach_of_iter (by decide : f^[5] 3 = 1) reach_1
private theorem reach_2 : ∃ n : ℕ, T 2 n = 1 := reach_of_iter (by decide : f^[2] 2 = 3) reach_3
private theorem reach_100 : ∃ n : ℕ, T 100 n = 1 := reach_of_iter (by decide : f^[5] 100 = 1) reach_1
private theorem reach_345 : ∃ n : ℕ, T 345 n = 1 := reach_of_iter (by decide : f^[5] 345 = 100) reach_100
private theorem reach_39 : ∃ n : ℕ, T 39 n = 1 := reach_of_iter (by decide : f^[5] 39 = 345) reach_345
private theorem reach_130 : ∃ n : ℕ, T 130 n = 1 := reach_of_iter (by decide : f^[5] 130 = 39) reach_39
private theorem reach_14 : ∃ n : ℕ, T 14 n = 1 := reach_of_iter (by decide : f^[5] 14 = 130) reach_130
private theorem reach_45 : ∃ n : ℕ, T 45 n = 1 := reach_of_iter (by decide : f^[5] 45 = 14) reach_14
private theorem reach_7 : ∃ n : ℕ, T 7 n = 1 := reach_of_iter (by decide : f^[1] 7 = 45) reach_45
private theorem reach_12 : ∃ n : ℕ, T 12 n = 1 := reach_of_iter (by decide : f^[3] 12 = 3) reach_3
private theorem reach_17 : ∃ n : ℕ, T 17 n = 1 := reach_of_iter (by decide : f^[3] 17 = 130) reach_130
private theorem reach_200 : ∃ n : ℕ, T 200 n = 1 := reach_of_iter (by decide : f^[5] 200 = 2) reach_2
private theorem reach_22 : ∃ n : ℕ, T 22 n = 1 := reach_of_iter (by decide : f^[5] 22 = 200) reach_200
private theorem reach_27 : ∃ n : ℕ, T 27 n = 1 := reach_of_iter (by decide : f^[3] 27 = 200) reach_200
private theorem reach_32 : ∃ n : ℕ, T 32 n = 1 := reach_of_iter (by decide : f^[2] 32 = 39) reach_39
private theorem reach_37 : ∃ n : ℕ, T 37 n = 1 := reach_of_iter (by decide : f^[2] 37 = 45) reach_45
private theorem reach_310 : ∃ n : ℕ, T 310 n = 1 := reach_of_iter (by decide : f^[5] 310 = 3) reach_3
private theorem reach_42 : ∃ n : ℕ, T 42 n = 1 := reach_of_iter (by decide : f^[3] 42 = 310) reach_310
private theorem reach_47 : ∃ n : ℕ, T 47 n = 1 := reach_of_iter (by decide : f^[3] 47 = 345) reach_345
private theorem reach_104 : ∃ n : ℕ, T 104 n = 1 := reach_of_iter (by decide : f^[5] 104 = 1) reach_1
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
private theorem reach_1400 : ∃ n : ℕ, T 1400 n = 1 := reach_of_iter (by decide : f^[5] 1400 = 410) reach_410
private theorem reach_161 : ∃ n : ℕ, T 161 n = 1 := reach_of_iter (by decide : f^[5] 161 = 1400) reach_1400
private theorem reach_555 : ∃ n : ℕ, T 555 n = 1 := reach_of_iter (by decide : f^[5] 555 = 161) reach_161
private theorem reach_63 : ∃ n : ℕ, T 63 n = 1 := reach_of_iter (by decide : f^[5] 63 = 555) reach_555
private theorem reach_52 : ∃ n : ℕ, T 52 n = 1 := reach_of_iter (by decide : f^[2] 52 = 63) reach_63
private theorem reach_57 : ∃ n : ℕ, T 57 n = 1 := reach_of_iter (by decide : f^[1] 57 = 345) reach_345
private theorem reach_62 : ∃ n : ℕ, T 62 n = 1 := reach_of_iter (by decide : f^[4] 62 = 3) reach_3
private theorem reach_1240 : ∃ n : ℕ, T 1240 n = 1 := reach_of_iter (by decide : f^[5] 1240 = 358) reach_358
private theorem reach_142 : ∃ n : ℕ, T 142 n = 1 := reach_of_iter (by decide : f^[5] 142 = 1240) reach_1240
private theorem reach_490 : ∃ n : ℕ, T 490 n = 1 := reach_of_iter (by decide : f^[5] 490 = 142) reach_142
private theorem reach_67 : ∃ n : ℕ, T 67 n = 1 := reach_of_iter (by decide : f^[3] 67 = 490) reach_490
private theorem reach_435 : ∃ n : ℕ, T 435 n = 1 := reach_of_iter (by decide : f^[5] 435 = 130) reach_130
private theorem reach_72 : ∃ n : ℕ, T 72 n = 1 := reach_of_iter (by decide : f^[1] 72 = 435) reach_435
private theorem reach_93 : ∃ n : ℕ, T 93 n = 1 := reach_of_iter (by decide : f^[5] 93 = 27) reach_27
private theorem reach_77 : ∃ n : ℕ, T 77 n = 1 := reach_of_iter (by decide : f^[2] 77 = 93) reach_93
private theorem reach_82 : ∃ n : ℕ, T 82 n = 1 := reach_of_iter (by decide : f^[4] 82 = 119) reach_119
private theorem reach_87 : ∃ n : ℕ, T 87 n = 1 := reach_of_iter (by decide : f^[4] 87 = 130) reach_130
private theorem reach_92 : ∃ n : ℕ, T 92 n = 1 := reach_of_iter (by decide : f^[1] 92 = 555) reach_555
private theorem reach_205 : ∃ n : ℕ, T 205 n = 1 := reach_of_iter (by decide : f^[5] 205 = 2) reach_2
private theorem reach_705 : ∃ n : ℕ, T 705 n = 1 := reach_of_iter (by decide : f^[5] 705 = 205) reach_205
private theorem reach_97 : ∃ n : ℕ, T 97 n = 1 := reach_of_iter (by decide : f^[3] 97 = 705) reach_705
private theorem reach_536 : ∃ n : ℕ, T 536 n = 1 := reach_of_iter (by decide : f^[5] 536 = 4640) reach_4640
private theorem reach_1855 : ∃ n : ℕ, T 1855 n = 1 := reach_of_iter (by decide : f^[5] 1855 = 536) reach_536
private theorem reach_214 : ∃ n : ℕ, T 214 n = 1 := reach_of_iter (by decide : f^[5] 214 = 1855) reach_1855
private theorem reach_740 : ∃ n : ℕ, T 740 n = 1 := reach_of_iter (by decide : f^[5] 740 = 214) reach_214
private theorem reach_102 : ∃ n : ℕ, T 102 n = 1 := reach_of_iter (by decide : f^[3] 102 = 740) reach_740
private theorem reach_46 : ∃ n : ℕ, T 46 n = 1 := reach_of_iter (by decide : f^[5] 46 = 410) reach_410
private theorem reach_155 : ∃ n : ℕ, T 155 n = 1 := reach_of_iter (by decide : f^[5] 155 = 46) reach_46
private theorem reach_107 : ∃ n : ℕ, T 107 n = 1 := reach_of_iter (by decide : f^[4] 107 = 155) reach_155
private theorem reach_112 : ∃ n : ℕ, T 112 n = 1 := reach_of_iter (by decide : f^[3] 112 = 27) reach_27
private theorem reach_117 : ∃ n : ℕ, T 117 n = 1 := reach_of_iter (by decide : f^[1] 117 = 705) reach_705
private theorem reach_370 : ∃ n : ℕ, T 370 n = 1 := reach_of_iter (by decide : f^[5] 370 = 107) reach_107
private theorem reach_1280 : ∃ n : ℕ, T 1280 n = 1 := reach_of_iter (by decide : f^[5] 1280 = 370) reach_370
private theorem reach_147 : ∃ n : ℕ, T 147 n = 1 := reach_of_iter (by decide : f^[5] 147 = 1280) reach_1280
private theorem reach_122 : ∃ n : ℕ, T 122 n = 1 := reach_of_iter (by decide : f^[2] 122 = 147) reach_147
private theorem reach_266 : ∃ n : ℕ, T 266 n = 1 := reach_of_iter (by decide : f^[5] 266 = 77) reach_77
private theorem reach_920 : ∃ n : ℕ, T 920 n = 1 := reach_of_iter (by decide : f^[5] 920 = 266) reach_266
private theorem reach_127 : ∃ n : ℕ, T 127 n = 1 := reach_of_iter (by decide : f^[3] 127 = 920) reach_920
private theorem reach_159 : ∃ n : ℕ, T 159 n = 1 := reach_of_iter (by decide : f^[5] 159 = 46) reach_46
private theorem reach_132 : ∃ n : ℕ, T 132 n = 1 := reach_of_iter (by decide : f^[2] 132 = 159) reach_159
private theorem reach_137 : ∃ n : ℕ, T 137 n = 1 := reach_of_iter (by decide : f^[4] 137 = 200) reach_200
private theorem reach_265 : ∃ n : ℕ, T 265 n = 1 := reach_of_iter (by decide : f^[5] 265 = 77) reach_77
private theorem reach_915 : ∃ n : ℕ, T 915 n = 1 := reach_of_iter (by decide : f^[5] 915 = 265) reach_265
private theorem reach_152 : ∃ n : ℕ, T 152 n = 1 := reach_of_iter (by decide : f^[1] 152 = 915) reach_915
private theorem reach_1420 : ∃ n : ℕ, T 1420 n = 1 := reach_of_iter (by decide : f^[5] 1420 = 410) reach_410
private theorem reach_4915 : ∃ n : ℕ, T 4915 n = 1 := reach_of_iter (by decide : f^[5] 4915 = 1420) reach_1420
private theorem reach_568 : ∃ n : ℕ, T 568 n = 1 := reach_of_iter (by decide : f^[5] 568 = 4915) reach_4915
private theorem reach_1970 : ∃ n : ℕ, T 1970 n = 1 := reach_of_iter (by decide : f^[5] 1970 = 568) reach_568
private theorem reach_227 : ∃ n : ℕ, T 227 n = 1 := reach_of_iter (by decide : f^[5] 227 = 1970) reach_1970
private theorem reach_157 : ∃ n : ℕ, T 157 n = 1 := reach_of_iter (by decide : f^[4] 157 = 227) reach_227
private theorem reach_162 : ∃ n : ℕ, T 162 n = 1 := reach_of_iter (by decide : f^[3] 162 = 39) reach_39
private theorem reach_1455 : ∃ n : ℕ, T 1455 n = 1 := reach_of_iter (by decide : f^[5] 1455 = 14) reach_14
private theorem reach_167 : ∃ n : ℕ, T 167 n = 1 := reach_of_iter (by decide : f^[5] 167 = 1455) reach_1455
private theorem reach_172 : ∃ n : ℕ, T 172 n = 1 := reach_of_iter (by decide : f^[1] 172 = 1035) reach_1035
private theorem reach_177 : ∃ n : ℕ, T 177 n = 1 := reach_of_iter (by decide : f^[3] 177 = 1280) reach_1280
private theorem reach_316 : ∃ n : ℕ, T 316 n = 1 := reach_of_iter (by decide : f^[5] 316 = 92) reach_92
private theorem reach_1095 : ∃ n : ℕ, T 1095 n = 1 := reach_of_iter (by decide : f^[5] 1095 = 316) reach_316
private theorem reach_182 : ∃ n : ℕ, T 182 n = 1 := reach_of_iter (by decide : f^[1] 182 = 1095) reach_1095
private theorem reach_187 : ∃ n : ℕ, T 187 n = 1 := reach_of_iter (by decide : f^[3] 187 = 45) reach_45
private theorem reach_579 : ∃ n : ℕ, T 579 n = 1 := reach_of_iter (by decide : f^[5] 579 = 167) reach_167
private theorem reach_2005 : ∃ n : ℕ, T 2005 n = 1 := reach_of_iter (by decide : f^[5] 2005 = 579) reach_579
private theorem reach_231 : ∃ n : ℕ, T 231 n = 1 := reach_of_iter (by decide : f^[5] 231 = 2005) reach_2005
private theorem reach_192 : ∃ n : ℕ, T 192 n = 1 := reach_of_iter (by decide : f^[2] 192 = 231) reach_231
private theorem reach_197 : ∃ n : ℕ, T 197 n = 1 := reach_of_iter (by decide : f^[5] 197 = 57) reach_57
private theorem reach_128 : ∃ n : ℕ, T 128 n = 1 := reach_of_iter (by decide : f^[5] 128 = 37) reach_37
private theorem reach_440 : ∃ n : ℕ, T 440 n = 1 := reach_of_iter (by decide : f^[5] 440 = 128) reach_128
private theorem reach_1520 : ∃ n : ℕ, T 1520 n = 1 := reach_of_iter (by decide : f^[5] 1520 = 440) reach_440
private theorem reach_5270 : ∃ n : ℕ, T 5270 n = 1 := reach_of_iter (by decide : f^[5] 5270 = 1520) reach_1520
private theorem reach_609 : ∃ n : ℕ, T 609 n = 1 := reach_of_iter (by decide : f^[5] 609 = 5270) reach_5270
private theorem reach_2110 : ∃ n : ℕ, T 2110 n = 1 := reach_of_iter (by decide : f^[5] 2110 = 609) reach_609
private theorem reach_243 : ∃ n : ℕ, T 243 n = 1 := reach_of_iter (by decide : f^[5] 243 = 2110) reach_2110
private theorem reach_202 : ∃ n : ℕ, T 202 n = 1 := reach_of_iter (by decide : f^[2] 202 = 243) reach_243
private theorem reach_207 : ∃ n : ℕ, T 207 n = 1 := reach_of_iter (by decide : f^[4] 207 = 299) reach_299
private theorem reach_212 : ∃ n : ℕ, T 212 n = 1 := reach_of_iter (by decide : f^[4] 212 = 310) reach_310
private theorem reach_1415 : ∃ n : ℕ, T 1415 n = 1 := reach_of_iter (by decide : f^[5] 1415 = 410) reach_410
private theorem reach_4910 : ∃ n : ℕ, T 4910 n = 1 := reach_of_iter (by decide : f^[5] 4910 = 1415) reach_1415
private theorem reach_567 : ∃ n : ℕ, T 567 n = 1 := reach_of_iter (by decide : f^[5] 567 = 4910) reach_4910
private theorem reach_1965 : ∃ n : ℕ, T 1965 n = 1 := reach_of_iter (by decide : f^[5] 1965 = 567) reach_567
private theorem reach_226 : ∃ n : ℕ, T 226 n = 1 := reach_of_iter (by decide : f^[5] 226 = 1965) reach_1965
private theorem reach_784 : ∃ n : ℕ, T 784 n = 1 := reach_of_iter (by decide : f^[5] 784 = 226) reach_226
private theorem reach_2720 : ∃ n : ℕ, T 2720 n = 1 := reach_of_iter (by decide : f^[5] 2720 = 784) reach_784
private theorem reach_314 : ∃ n : ℕ, T 314 n = 1 := reach_of_iter (by decide : f^[5] 314 = 2720) reach_2720
private theorem reach_217 : ∃ n : ℕ, T 217 n = 1 := reach_of_iter (by decide : f^[4] 217 = 314) reach_314
private theorem reach_1335 : ∃ n : ℕ, T 1335 n = 1 := reach_of_iter (by decide : f^[5] 1335 = 386) reach_386
private theorem reach_222 : ∃ n : ℕ, T 222 n = 1 := reach_of_iter (by decide : f^[1] 222 = 1335) reach_1335
private theorem reach_232 : ∃ n : ℕ, T 232 n = 1 := reach_of_iter (by decide : f^[5] 232 = 67) reach_67
private theorem reach_237 : ∃ n : ℕ, T 237 n = 1 := reach_of_iter (by decide : f^[3] 237 = 57) reach_57
private theorem reach_242 : ∃ n : ℕ, T 242 n = 1 := reach_of_iter (by decide : f^[1] 242 = 1455) reach_1455
private theorem reach_179 : ∃ n : ℕ, T 179 n = 1 := reach_of_iter (by decide : f^[5] 179 = 52) reach_52
private theorem reach_620 : ∃ n : ℕ, T 620 n = 1 := reach_of_iter (by decide : f^[5] 620 = 179) reach_179
private theorem reach_2145 : ∃ n : ℕ, T 2145 n = 1 := reach_of_iter (by decide : f^[5] 2145 = 620) reach_620
private theorem reach_247 : ∃ n : ℕ, T 247 n = 1 := reach_of_iter (by decide : f^[5] 247 = 2145) reach_2145
private theorem reach_437 : ∃ n : ℕ, T 437 n = 1 := reach_of_iter (by decide : f^[5] 437 = 130) reach_130
private theorem reach_1515 : ∃ n : ℕ, T 1515 n = 1 := reach_of_iter (by decide : f^[5] 1515 = 437) reach_437
private theorem reach_252 : ∃ n : ℕ, T 252 n = 1 := reach_of_iter (by decide : f^[1] 252 = 1515) reach_1515
private theorem reach_257 : ∃ n : ℕ, T 257 n = 1 := reach_of_iter (by decide : f^[3] 257 = 1855) reach_1855
private theorem reach_262 : ∃ n : ℕ, T 262 n = 1 := reach_of_iter (by decide : f^[3] 262 = 63) reach_63
private theorem reach_267 : ∃ n : ℕ, T 267 n = 1 := reach_of_iter (by decide : f^[4] 267 = 386) reach_386
private theorem reach_272 : ∃ n : ℕ, T 272 n = 1 := reach_of_iter (by decide : f^[3] 272 = 1965) reach_1965
private theorem reach_333 : ∃ n : ℕ, T 333 n = 1 := reach_of_iter (by decide : f^[5] 333 = 100) reach_100
private theorem reach_277 : ∃ n : ℕ, T 277 n = 1 := reach_of_iter (by decide : f^[2] 277 = 333) reach_333
private theorem reach_2445 : ∃ n : ℕ, T 2445 n = 1 := reach_of_iter (by decide : f^[5] 2445 = 705) reach_705
private theorem reach_282 : ∃ n : ℕ, T 282 n = 1 := reach_of_iter (by decide : f^[5] 282 = 2445) reach_2445
private theorem reach_287 : ∃ n : ℕ, T 287 n = 1 := reach_of_iter (by decide : f^[2] 287 = 345) reach_345
private theorem reach_292 : ∃ n : ℕ, T 292 n = 1 := reach_of_iter (by decide : f^[3] 292 = 2110) reach_2110
private theorem reach_297 : ∃ n : ℕ, T 297 n = 1 := reach_of_iter (by decide : f^[3] 297 = 2145) reach_2145
private theorem reach_629 : ∃ n : ℕ, T 629 n = 1 := reach_of_iter (by decide : f^[5] 629 = 182) reach_182
private theorem reach_2180 : ∃ n : ℕ, T 2180 n = 1 := reach_of_iter (by decide : f^[5] 2180 = 629) reach_629
private theorem reach_302 : ∃ n : ℕ, T 302 n = 1 := reach_of_iter (by decide : f^[3] 302 = 2180) reach_2180
private theorem reach_423 : ∃ n : ℕ, T 423 n = 1 := reach_of_iter (by decide : f^[5] 423 = 122) reach_122
private theorem reach_1466 : ∃ n : ℕ, T 1466 n = 1 := reach_of_iter (by decide : f^[5] 1466 = 423) reach_423
private theorem reach_5087 : ∃ n : ℕ, T 5087 n = 1 := reach_of_iter (by decide : f^[5] 5087 = 1466) reach_1466
private theorem reach_17660 : ∃ n : ℕ, T 17660 n = 1 := reach_of_iter (by decide : f^[5] 17660 = 5087) reach_5087
private theorem reach_2043 : ∃ n : ℕ, T 2043 n = 1 := reach_of_iter (by decide : f^[5] 2043 = 17660) reach_17660
private theorem reach_7091 : ∃ n : ℕ, T 7091 n = 1 := reach_of_iter (by decide : f^[5] 7091 = 2043) reach_2043
private theorem reach_24620 : ∃ n : ℕ, T 24620 n = 1 := reach_of_iter (by decide : f^[5] 24620 = 7091) reach_7091
private theorem reach_2849 : ∃ n : ℕ, T 2849 n = 1 := reach_of_iter (by decide : f^[5] 2849 = 24620) reach_24620
private theorem reach_9890 : ∃ n : ℕ, T 9890 n = 1 := reach_of_iter (by decide : f^[5] 9890 = 2849) reach_2849
private theorem reach_1144 : ∃ n : ℕ, T 1144 n = 1 := reach_of_iter (by decide : f^[5] 1144 = 9890) reach_9890
private theorem reach_3970 : ∃ n : ℕ, T 3970 n = 1 := reach_of_iter (by decide : f^[5] 3970 = 1144) reach_1144
private theorem reach_13780 : ∃ n : ℕ, T 13780 n = 1 := reach_of_iter (by decide : f^[5] 13780 = 3970) reach_3970
private theorem reach_1594 : ∃ n : ℕ, T 1594 n = 1 := reach_of_iter (by decide : f^[5] 1594 = 13780) reach_13780
private theorem reach_5530 : ∃ n : ℕ, T 5530 n = 1 := reach_of_iter (by decide : f^[5] 5530 = 1594) reach_1594
private theorem reach_639 : ∃ n : ℕ, T 639 n = 1 := reach_of_iter (by decide : f^[5] 639 = 5530) reach_5530
private theorem reach_2215 : ∃ n : ℕ, T 2215 n = 1 := reach_of_iter (by decide : f^[5] 2215 = 639) reach_639
private theorem reach_307 : ∃ n : ℕ, T 307 n = 1 := reach_of_iter (by decide : f^[3] 307 = 2215) reach_2215
private theorem reach_312 : ∃ n : ℕ, T 312 n = 1 := reach_of_iter (by decide : f^[5] 312 = 3) reach_3
private theorem reach_2290 : ∃ n : ℕ, T 2290 n = 1 := reach_of_iter (by decide : f^[5] 2290 = 22) reach_22
private theorem reach_317 : ∃ n : ℕ, T 317 n = 1 := reach_of_iter (by decide : f^[3] 317 = 2290) reach_2290
private theorem reach_322 : ∃ n : ℕ, T 322 n = 1 := reach_of_iter (by decide : f^[5] 322 = 93) reach_93
private theorem reach_327 : ∃ n : ℕ, T 327 n = 1 := reach_of_iter (by decide : f^[1] 327 = 1965) reach_1965
private theorem reach_23 : ∃ n : ℕ, T 23 n = 1 := reach_of_iter (by decide : f^[5] 23 = 205) reach_205
private theorem reach_2395 : ∃ n : ℕ, T 2395 n = 1 := reach_of_iter (by decide : f^[5] 2395 = 23) reach_23
private theorem reach_332 : ∃ n : ℕ, T 332 n = 1 := reach_of_iter (by decide : f^[3] 332 = 2395) reach_2395
private theorem reach_337 : ∃ n : ℕ, T 337 n = 1 := reach_of_iter (by decide : f^[4] 337 = 490) reach_490
private theorem reach_4275 : ∃ n : ℕ, T 4275 n = 1 := reach_of_iter (by decide : f^[5] 4275 = 1240) reach_1240
private theorem reach_494 : ∃ n : ℕ, T 494 n = 1 := reach_of_iter (by decide : f^[5] 494 = 4275) reach_4275
private theorem reach_342 : ∃ n : ℕ, T 342 n = 1 := reach_of_iter (by decide : f^[4] 342 = 494) reach_494
private theorem reach_537 : ∃ n : ℕ, T 537 n = 1 := reach_of_iter (by decide : f^[5] 537 = 155) reach_155
private theorem reach_1864 : ∃ n : ℕ, T 1864 n = 1 := reach_of_iter (by decide : f^[5] 1864 = 537) reach_537
private theorem reach_6470 : ∃ n : ℕ, T 6470 n = 1 := reach_of_iter (by decide : f^[5] 6470 = 1864) reach_1864
private theorem reach_22450 : ∃ n : ℕ, T 22450 n = 1 := reach_of_iter (by decide : f^[5] 22450 = 6470) reach_6470
private theorem reach_2597 : ∃ n : ℕ, T 2597 n = 1 := reach_of_iter (by decide : f^[5] 2597 = 22450) reach_22450
private theorem reach_9015 : ∃ n : ℕ, T 9015 n = 1 := reach_of_iter (by decide : f^[5] 9015 = 2597) reach_2597
private theorem reach_1042 : ∃ n : ℕ, T 1042 n = 1 := reach_of_iter (by decide : f^[5] 1042 = 9015) reach_9015
private theorem reach_3615 : ∃ n : ℕ, T 3615 n = 1 := reach_of_iter (by decide : f^[5] 3615 = 1042) reach_1042
private theorem reach_417 : ∃ n : ℕ, T 417 n = 1 := reach_of_iter (by decide : f^[5] 417 = 3615) reach_3615
private theorem reach_347 : ∃ n : ℕ, T 347 n = 1 := reach_of_iter (by decide : f^[2] 347 = 417) reach_417
private theorem reach_352 : ∃ n : ℕ, T 352 n = 1 := reach_of_iter (by decide : f^[2] 352 = 423) reach_423
private theorem reach_357 : ∃ n : ℕ, T 357 n = 1 := reach_of_iter (by decide : f^[1] 357 = 2145) reach_2145
private theorem reach_362 : ∃ n : ℕ, T 362 n = 1 := reach_of_iter (by decide : f^[2] 362 = 435) reach_435
private theorem reach_441 : ∃ n : ℕ, T 441 n = 1 := reach_of_iter (by decide : f^[5] 441 = 128) reach_128
private theorem reach_367 : ∃ n : ℕ, T 367 n = 1 := reach_of_iter (by decide : f^[2] 367 = 441) reach_441
private theorem reach_372 : ∃ n : ℕ, T 372 n = 1 := reach_of_iter (by decide : f^[4] 372 = 537) reach_537
private theorem reach_377 : ∃ n : ℕ, T 377 n = 1 := reach_of_iter (by decide : f^[3] 377 = 2720) reach_2720
private theorem reach_551 : ∃ n : ℕ, T 551 n = 1 := reach_of_iter (by decide : f^[5] 551 = 159) reach_159
private theorem reach_382 : ∃ n : ℕ, T 382 n = 1 := reach_of_iter (by decide : f^[4] 382 = 551) reach_551
private theorem reach_387 : ∃ n : ℕ, T 387 n = 1 := reach_of_iter (by decide : f^[3] 387 = 93) reach_93
private theorem reach_680 : ∃ n : ℕ, T 680 n = 1 := reach_of_iter (by decide : f^[5] 680 = 197) reach_197
private theorem reach_2355 : ∃ n : ℕ, T 2355 n = 1 := reach_of_iter (by decide : f^[5] 2355 = 680) reach_680
private theorem reach_392 : ∃ n : ℕ, T 392 n = 1 := reach_of_iter (by decide : f^[1] 392 = 2355) reach_2355
private theorem reach_596 : ∃ n : ℕ, T 596 n = 1 := reach_of_iter (by decide : f^[5] 596 = 172) reach_172
private theorem reach_2065 : ∃ n : ℕ, T 2065 n = 1 := reach_of_iter (by decide : f^[5] 2065 = 596) reach_596
private theorem reach_7150 : ∃ n : ℕ, T 7150 n = 1 := reach_of_iter (by decide : f^[5] 7150 = 2065) reach_2065
private theorem reach_826 : ∃ n : ℕ, T 826 n = 1 := reach_of_iter (by decide : f^[5] 826 = 7150) reach_7150
private theorem reach_2865 : ∃ n : ℕ, T 2865 n = 1 := reach_of_iter (by decide : f^[5] 2865 = 826) reach_826
private theorem reach_397 : ∃ n : ℕ, T 397 n = 1 := reach_of_iter (by decide : f^[3] 397 = 2865) reach_2865
private theorem reach_700 : ∃ n : ℕ, T 700 n = 1 := reach_of_iter (by decide : f^[5] 700 = 205) reach_205
private theorem reach_2415 : ∃ n : ℕ, T 2415 n = 1 := reach_of_iter (by decide : f^[5] 2415 = 700) reach_700
private theorem reach_402 : ∃ n : ℕ, T 402 n = 1 := reach_of_iter (by decide : f^[1] 402 = 2415) reach_2415
private theorem reach_407 : ∃ n : ℕ, T 407 n = 1 := reach_of_iter (by decide : f^[1] 407 = 2445) reach_2445
private theorem reach_412 : ∃ n : ℕ, T 412 n = 1 := reach_of_iter (by decide : f^[5] 412 = 119) reach_119
private theorem reach_422 : ∃ n : ℕ, T 422 n = 1 := reach_of_iter (by decide : f^[4] 422 = 609) reach_609
private theorem reach_2565 : ∃ n : ℕ, T 2565 n = 1 := reach_of_iter (by decide : f^[5] 2565 = 740) reach_740
private theorem reach_427 : ∃ n : ℕ, T 427 n = 1 := reach_of_iter (by decide : f^[1] 427 = 2565) reach_2565
private theorem reach_748 : ∃ n : ℕ, T 748 n = 1 := reach_of_iter (by decide : f^[5] 748 = 6470) reach_6470
private theorem reach_2595 : ∃ n : ℕ, T 2595 n = 1 := reach_of_iter (by decide : f^[5] 2595 = 748) reach_748
private theorem reach_432 : ∃ n : ℕ, T 432 n = 1 := reach_of_iter (by decide : f^[1] 432 = 2595) reach_2595
private theorem reach_3190 : ∃ n : ℕ, T 3190 n = 1 := reach_of_iter (by decide : f^[5] 3190 = 920) reach_920
private theorem reach_442 : ∃ n : ℕ, T 442 n = 1 := reach_of_iter (by decide : f^[3] 442 = 3190) reach_3190
private theorem reach_447 : ∃ n : ℕ, T 447 n = 1 := reach_of_iter (by decide : f^[2] 447 = 537) reach_537
private theorem reach_783 : ∃ n : ℕ, T 783 n = 1 := reach_of_iter (by decide : f^[5] 783 = 226) reach_226
private theorem reach_2715 : ∃ n : ℕ, T 2715 n = 1 := reach_of_iter (by decide : f^[5] 2715 = 783) reach_783
private theorem reach_452 : ∃ n : ℕ, T 452 n = 1 := reach_of_iter (by decide : f^[1] 452 = 2715) reach_2715
private theorem reach_4750 : ∃ n : ℕ, T 4750 n = 1 := reach_of_iter (by decide : f^[5] 4750 = 46) reach_46
private theorem reach_549 : ∃ n : ℕ, T 549 n = 1 := reach_of_iter (by decide : f^[5] 549 = 4750) reach_4750
private theorem reach_457 : ∃ n : ℕ, T 457 n = 1 := reach_of_iter (by decide : f^[2] 457 = 549) reach_549
private theorem reach_462 : ∃ n : ℕ, T 462 n = 1 := reach_of_iter (by decide : f^[2] 462 = 555) reach_555
private theorem reach_4855 : ∃ n : ℕ, T 4855 n = 1 := reach_of_iter (by decide : f^[5] 4855 = 1400) reach_1400
private theorem reach_561 : ∃ n : ℕ, T 561 n = 1 := reach_of_iter (by decide : f^[5] 561 = 4855) reach_4855
private theorem reach_467 : ∃ n : ℕ, T 467 n = 1 := reach_of_iter (by decide : f^[2] 467 = 561) reach_561
private theorem reach_472 : ∃ n : ℕ, T 472 n = 1 := reach_of_iter (by decide : f^[2] 472 = 567) reach_567
private theorem reach_477 : ∃ n : ℕ, T 477 n = 1 := reach_of_iter (by decide : f^[1] 477 = 2865) reach_2865
private theorem reach_482 : ∃ n : ℕ, T 482 n = 1 := reach_of_iter (by decide : f^[2] 482 = 579) reach_579
private theorem reach_487 : ∃ n : ℕ, T 487 n = 1 := reach_of_iter (by decide : f^[3] 487 = 117) reach_117
private theorem reach_492 : ∃ n : ℕ, T 492 n = 1 := reach_of_iter (by decide : f^[5] 492 = 142) reach_142
private theorem reach_497 : ∃ n : ℕ, T 497 n = 1 := reach_of_iter (by decide : f^[5] 497 = 4305) reach_4305
private theorem reach_10825 : ∃ n : ℕ, T 10825 n = 1 := reach_of_iter (by decide : f^[5] 10825 = 104) reach_104
private theorem reach_1252 : ∃ n : ℕ, T 1252 n = 1 := reach_of_iter (by decide : f^[5] 1252 = 10825) reach_10825
private theorem reach_4345 : ∃ n : ℕ, T 4345 n = 1 := reach_of_iter (by decide : f^[5] 4345 = 1252) reach_1252
private theorem reach_502 : ∃ n : ℕ, T 502 n = 1 := reach_of_iter (by decide : f^[5] 502 = 4345) reach_4345
private theorem reach_507 : ∃ n : ℕ, T 507 n = 1 := reach_of_iter (by decide : f^[2] 507 = 609) reach_609
private theorem reach_512 : ∃ n : ℕ, T 512 n = 1 := reach_of_iter (by decide : f^[4] 512 = 740) reach_740
private theorem reach_1551 : ∃ n : ℕ, T 1551 n = 1 := reach_of_iter (by decide : f^[5] 1551 = 447) reach_447
private theorem reach_5380 : ∃ n : ℕ, T 5380 n = 1 := reach_of_iter (by decide : f^[5] 5380 = 1551) reach_1551
private theorem reach_621 : ∃ n : ℕ, T 621 n = 1 := reach_of_iter (by decide : f^[5] 621 = 5380) reach_5380
private theorem reach_517 : ∃ n : ℕ, T 517 n = 1 := reach_of_iter (by decide : f^[2] 517 = 621) reach_621
private theorem reach_753 : ∃ n : ℕ, T 753 n = 1 := reach_of_iter (by decide : f^[5] 753 = 217) reach_217
private theorem reach_522 : ∃ n : ℕ, T 522 n = 1 := reach_of_iter (by decide : f^[4] 522 = 753) reach_753
private theorem reach_527 : ∃ n : ℕ, T 527 n = 1 := reach_of_iter (by decide : f^[5] 527 = 152) reach_152
private theorem reach_532 : ∃ n : ℕ, T 532 n = 1 := reach_of_iter (by decide : f^[2] 532 = 639) reach_639
private theorem reach_741 : ∃ n : ℕ, T 741 n = 1 := reach_of_iter (by decide : f^[5] 741 = 214) reach_214
private theorem reach_77187 : ∃ n : ℕ, T 77187 n = 1 := reach_of_iter (by decide : f^[5] 77187 = 741) reach_741
private theorem reach_268005 : ∃ n : ℕ, T 268005 n = 1 := reach_of_iter (by decide : f^[5] 268005 = 77187) reach_77187
private theorem reach_930560 : ∃ n : ℕ, T 930560 n = 1 := reach_of_iter (by decide : f^[5] 930560 = 268005) reach_268005
private theorem reach_107703 : ∃ n : ℕ, T 107703 n = 1 := reach_of_iter (by decide : f^[5] 107703 = 930560) reach_930560
private theorem reach_373965 : ∃ n : ℕ, T 373965 n = 1 := reach_of_iter (by decide : f^[5] 373965 = 107703) reach_107703
private theorem reach_43282 : ∃ n : ℕ, T 43282 n = 1 := reach_of_iter (by decide : f^[5] 43282 = 373965) reach_373965
private theorem reach_150280 : ∃ n : ℕ, T 150280 n = 1 := reach_of_iter (by decide : f^[5] 150280 = 43282) reach_43282
private theorem reach_17392 : ∃ n : ℕ, T 17392 n = 1 := reach_of_iter (by decide : f^[5] 17392 = 150280) reach_150280
private theorem reach_60385 : ∃ n : ℕ, T 60385 n = 1 := reach_of_iter (by decide : f^[5] 60385 = 17392) reach_17392
private theorem reach_6988 : ∃ n : ℕ, T 6988 n = 1 := reach_of_iter (by decide : f^[5] 6988 = 60385) reach_60385
private theorem reach_24260 : ∃ n : ℕ, T 24260 n = 1 := reach_of_iter (by decide : f^[5] 24260 = 6988) reach_6988
private theorem reach_2807 : ∃ n : ℕ, T 2807 n = 1 := reach_of_iter (by decide : f^[5] 2807 = 24260) reach_24260
private theorem reach_9745 : ∃ n : ℕ, T 9745 n = 1 := reach_of_iter (by decide : f^[5] 9745 = 2807) reach_2807
private theorem reach_1127 : ∃ n : ℕ, T 1127 n = 1 := reach_of_iter (by decide : f^[5] 1127 = 9745) reach_9745
private theorem reach_3910 : ∃ n : ℕ, T 3910 n = 1 := reach_of_iter (by decide : f^[5] 3910 = 1127) reach_1127
private theorem reach_542 : ∃ n : ℕ, T 542 n = 1 := reach_of_iter (by decide : f^[3] 542 = 3910) reach_3910
private theorem reach_6825 : ∃ n : ℕ, T 6825 n = 1 := reach_of_iter (by decide : f^[5] 6825 = 1970) reach_1970
private theorem reach_789 : ∃ n : ℕ, T 789 n = 1 := reach_of_iter (by decide : f^[5] 789 = 6825) reach_6825
private theorem reach_547 : ∃ n : ℕ, T 547 n = 1 := reach_of_iter (by decide : f^[4] 547 = 789) reach_789
private theorem reach_1378 : ∃ n : ℕ, T 1378 n = 1 := reach_of_iter (by decide : f^[5] 1378 = 397) reach_397
private theorem reach_4780 : ∃ n : ℕ, T 4780 n = 1 := reach_of_iter (by decide : f^[5] 4780 = 1378) reach_1378
private theorem reach_552 : ∃ n : ℕ, T 552 n = 1 := reach_of_iter (by decide : f^[5] 552 = 4780) reach_4780
private theorem reach_557 : ∃ n : ℕ, T 557 n = 1 := reach_of_iter (by decide : f^[1] 557 = 3345) reach_3345
private theorem reach_562 : ∃ n : ℕ, T 562 n = 1 := reach_of_iter (by decide : f^[4] 562 = 27) reach_27
private theorem reach_687 : ∃ n : ℕ, T 687 n = 1 := reach_of_iter (by decide : f^[5] 687 = 200) reach_200
private theorem reach_572 : ∃ n : ℕ, T 572 n = 1 := reach_of_iter (by decide : f^[2] 572 = 687) reach_687
private theorem reach_1239 : ∃ n : ℕ, T 1239 n = 1 := reach_of_iter (by decide : f^[5] 1239 = 357) reach_357
private theorem reach_4301 : ∃ n : ℕ, T 4301 n = 1 := reach_of_iter (by decide : f^[5] 4301 = 1239) reach_1239
private theorem reach_14930 : ∃ n : ℕ, T 14930 n = 1 := reach_of_iter (by decide : f^[5] 14930 = 4301) reach_4301
private theorem reach_1727 : ∃ n : ℕ, T 1727 n = 1 := reach_of_iter (by decide : f^[5] 1727 = 14930) reach_14930
private theorem reach_5995 : ∃ n : ℕ, T 5995 n = 1 := reach_of_iter (by decide : f^[5] 5995 = 1727) reach_1727
private theorem reach_693 : ∃ n : ℕ, T 693 n = 1 := reach_of_iter (by decide : f^[5] 693 = 5995) reach_5995
private theorem reach_577 : ∃ n : ℕ, T 577 n = 1 := reach_of_iter (by decide : f^[2] 577 = 693) reach_693
private theorem reach_1742 : ∃ n : ℕ, T 1742 n = 1 := reach_of_iter (by decide : f^[5] 1742 = 502) reach_502
private theorem reach_6045 : ∃ n : ℕ, T 6045 n = 1 := reach_of_iter (by decide : f^[5] 6045 = 1742) reach_1742
private theorem reach_699 : ∃ n : ℕ, T 699 n = 1 := reach_of_iter (by decide : f^[5] 699 = 6045) reach_6045
private theorem reach_582 : ∃ n : ℕ, T 582 n = 1 := reach_of_iter (by decide : f^[2] 582 = 699) reach_699
private theorem reach_587 : ∃ n : ℕ, T 587 n = 1 := reach_of_iter (by decide : f^[2] 587 = 705) reach_705
private theorem reach_711 : ∃ n : ℕ, T 711 n = 1 := reach_of_iter (by decide : f^[5] 711 = 205) reach_205
private theorem reach_592 : ∃ n : ℕ, T 592 n = 1 := reach_of_iter (by decide : f^[2] 592 = 711) reach_711
private theorem reach_597 : ∃ n : ℕ, T 597 n = 1 := reach_of_iter (by decide : f^[3] 597 = 4305) reach_4305
private theorem reach_602 : ∃ n : ℕ, T 602 n = 1 := reach_of_iter (by decide : f^[1] 602 = 3615) reach_3615
private theorem reach_729 : ∃ n : ℕ, T 729 n = 1 := reach_of_iter (by decide : f^[5] 729 = 7) reach_7
private theorem reach_607 : ∃ n : ℕ, T 607 n = 1 := reach_of_iter (by decide : f^[2] 607 = 729) reach_729
private theorem reach_612 : ∃ n : ℕ, T 612 n = 1 := reach_of_iter (by decide : f^[3] 612 = 147) reach_147
private theorem reach_617 : ∃ n : ℕ, T 617 n = 1 := reach_of_iter (by decide : f^[2] 617 = 741) reach_741
private theorem reach_622 : ∃ n : ℕ, T 622 n = 1 := reach_of_iter (by decide : f^[2] 622 = 747) reach_747
private theorem reach_627 : ∃ n : ℕ, T 627 n = 1 := reach_of_iter (by decide : f^[2] 627 = 753) reach_753
private theorem reach_2426 : ∃ n : ℕ, T 2426 n = 1 := reach_of_iter (by decide : f^[5] 2426 = 699) reach_699
private theorem reach_8420 : ∃ n : ℕ, T 8420 n = 1 := reach_of_iter (by decide : f^[5] 8420 = 2426) reach_2426
private theorem reach_974 : ∃ n : ℕ, T 974 n = 1 := reach_of_iter (by decide : f^[5] 974 = 8420) reach_8420
private theorem reach_3379 : ∃ n : ℕ, T 3379 n = 1 := reach_of_iter (by decide : f^[5] 3379 = 974) reach_974
private theorem reach_11732 : ∃ n : ℕ, T 11732 n = 1 := reach_of_iter (by decide : f^[5] 11732 = 3379) reach_3379
private theorem reach_40730 : ∃ n : ℕ, T 40730 n = 1 := reach_of_iter (by decide : f^[5] 40730 = 11732) reach_11732
private theorem reach_4713 : ∃ n : ℕ, T 4713 n = 1 := reach_of_iter (by decide : f^[5] 4713 = 40730) reach_40730
private theorem reach_16360 : ∃ n : ℕ, T 16360 n = 1 := reach_of_iter (by decide : f^[5] 16360 = 4713) reach_4713
private theorem reach_1892 : ∃ n : ℕ, T 1892 n = 1 := reach_of_iter (by decide : f^[5] 1892 = 16360) reach_16360
private theorem reach_6565 : ∃ n : ℕ, T 6565 n = 1 := reach_of_iter (by decide : f^[5] 6565 = 1892) reach_1892
private theorem reach_759 : ∃ n : ℕ, T 759 n = 1 := reach_of_iter (by decide : f^[5] 759 = 6565) reach_6565
private theorem reach_632 : ∃ n : ℕ, T 632 n = 1 := reach_of_iter (by decide : f^[2] 632 = 759) reach_759
private theorem reach_637 : ∃ n : ℕ, T 637 n = 1 := reach_of_iter (by decide : f^[4] 637 = 920) reach_920
private theorem reach_4630 : ∃ n : ℕ, T 4630 n = 1 := reach_of_iter (by decide : f^[5] 4630 = 1335) reach_1335
private theorem reach_642 : ∃ n : ℕ, T 642 n = 1 := reach_of_iter (by decide : f^[3] 642 = 4630) reach_4630
private theorem reach_388 : ∃ n : ℕ, T 388 n = 1 := reach_of_iter (by decide : f^[5] 388 = 112) reach_112
private theorem reach_1345 : ∃ n : ℕ, T 1345 n = 1 := reach_of_iter (by decide : f^[5] 1345 = 388) reach_388
private theorem reach_4665 : ∃ n : ℕ, T 4665 n = 1 := reach_of_iter (by decide : f^[5] 4665 = 1345) reach_1345
private theorem reach_647 : ∃ n : ℕ, T 647 n = 1 := reach_of_iter (by decide : f^[3] 647 = 4665) reach_4665
private theorem reach_652 : ∃ n : ℕ, T 652 n = 1 := reach_of_iter (by decide : f^[2] 652 = 783) reach_783
private theorem reach_657 : ∃ n : ℕ, T 657 n = 1 := reach_of_iter (by decide : f^[2] 657 = 789) reach_789
private theorem reach_662 : ∃ n : ℕ, T 662 n = 1 := reach_of_iter (by decide : f^[3] 662 = 159) reach_159
private theorem reach_801 : ∃ n : ℕ, T 801 n = 1 := reach_of_iter (by decide : f^[5] 801 = 231) reach_231
private theorem reach_667 : ∃ n : ℕ, T 667 n = 1 := reach_of_iter (by decide : f^[2] 667 = 801) reach_801
private theorem reach_8380 : ∃ n : ℕ, T 8380 n = 1 := reach_of_iter (by decide : f^[5] 8380 = 2415) reach_2415
private theorem reach_969 : ∃ n : ℕ, T 969 n = 1 := reach_of_iter (by decide : f^[5] 969 = 8380) reach_8380
private theorem reach_672 : ∃ n : ℕ, T 672 n = 1 := reach_of_iter (by decide : f^[4] 672 = 969) reach_969
private theorem reach_1045 : ∃ n : ℕ, T 1045 n = 1 := reach_of_iter (by decide : f^[5] 1045 = 302) reach_302
private theorem reach_3628 : ∃ n : ℕ, T 3628 n = 1 := reach_of_iter (by decide : f^[5] 3628 = 1045) reach_1045
private theorem reach_12595 : ∃ n : ℕ, T 12595 n = 1 := reach_of_iter (by decide : f^[5] 12595 = 3628) reach_3628
private theorem reach_1457 : ∃ n : ℕ, T 1457 n = 1 := reach_of_iter (by decide : f^[5] 1457 = 12595) reach_12595
private theorem reach_5055 : ∃ n : ℕ, T 5055 n = 1 := reach_of_iter (by decide : f^[5] 5055 = 1457) reach_1457
private theorem reach_584 : ∃ n : ℕ, T 584 n = 1 := reach_of_iter (by decide : f^[5] 584 = 5055) reach_5055
private theorem reach_2027 : ∃ n : ℕ, T 2027 n = 1 := reach_of_iter (by decide : f^[5] 2027 = 584) reach_584
private theorem reach_7035 : ∃ n : ℕ, T 7035 n = 1 := reach_of_iter (by decide : f^[5] 7035 = 2027) reach_2027
private theorem reach_813 : ∃ n : ℕ, T 813 n = 1 := reach_of_iter (by decide : f^[5] 813 = 7035) reach_7035
private theorem reach_677 : ∃ n : ℕ, T 677 n = 1 := reach_of_iter (by decide : f^[2] 677 = 813) reach_813
private theorem reach_682 : ∃ n : ℕ, T 682 n = 1 := reach_of_iter (by decide : f^[3] 682 = 4915) reach_4915
private theorem reach_837 : ∃ n : ℕ, T 837 n = 1 := reach_of_iter (by decide : f^[5] 837 = 242) reach_242
private theorem reach_697 : ∃ n : ℕ, T 697 n = 1 := reach_of_iter (by decide : f^[2] 697 = 837) reach_837
private theorem reach_843 : ∃ n : ℕ, T 843 n = 1 := reach_of_iter (by decide : f^[5] 843 = 243) reach_243
private theorem reach_702 : ∃ n : ℕ, T 702 n = 1 := reach_of_iter (by decide : f^[2] 702 = 843) reach_843
private theorem reach_1468 : ∃ n : ℕ, T 1468 n = 1 := reach_of_iter (by decide : f^[5] 1468 = 423) reach_423
private theorem reach_5095 : ∃ n : ℕ, T 5095 n = 1 := reach_of_iter (by decide : f^[5] 5095 = 1468) reach_1468
private theorem reach_707 : ∃ n : ℕ, T 707 n = 1 := reach_of_iter (by decide : f^[3] 707 = 5095) reach_5095
private theorem reach_712 : ∃ n : ℕ, T 712 n = 1 := reach_of_iter (by decide : f^[1] 712 = 4275) reach_4275
private theorem reach_717 : ∃ n : ℕ, T 717 n = 1 := reach_of_iter (by decide : f^[1] 717 = 4305) reach_4305
private theorem reach_6250 : ∃ n : ℕ, T 6250 n = 1 := reach_of_iter (by decide : f^[5] 6250 = 2) reach_2
private theorem reach_722 : ∃ n : ℕ, T 722 n = 1 := reach_of_iter (by decide : f^[5] 722 = 6250) reach_6250
private theorem reach_1048 : ∃ n : ℕ, T 1048 n = 1 := reach_of_iter (by decide : f^[5] 1048 = 302) reach_302
private theorem reach_727 : ∃ n : ℕ, T 727 n = 1 := reach_of_iter (by decide : f^[4] 727 = 1048) reach_1048
private theorem reach_1270 : ∃ n : ℕ, T 1270 n = 1 := reach_of_iter (by decide : f^[5] 1270 = 370) reach_370
private theorem reach_4395 : ∃ n : ℕ, T 4395 n = 1 := reach_of_iter (by decide : f^[5] 4395 = 1270) reach_1270
private theorem reach_732 : ∃ n : ℕ, T 732 n = 1 := reach_of_iter (by decide : f^[1] 732 = 4395) reach_4395
private theorem reach_737 : ∃ n : ℕ, T 737 n = 1 := reach_of_iter (by decide : f^[3] 737 = 177) reach_177
private theorem reach_742 : ∃ n : ℕ, T 742 n = 1 := reach_of_iter (by decide : f^[5] 742 = 214) reach_214
private theorem block_0_24 (q : ℕ) (hlo : 0 ≤ q) (hhi : q ≤ 24) :
    ∃ n : ℕ, T (5 * q + 2) n = 1 := by
  interval_cases q
  · exact reach_2
  · exact reach_7
  · exact reach_12
  · exact reach_17
  · exact reach_22
  · exact reach_27
  · exact reach_32
  · exact reach_37
  · exact reach_42
  · exact reach_47
  · exact reach_52
  · exact reach_57
  · exact reach_62
  · exact reach_67
  · exact reach_72
  · exact reach_77
  · exact reach_82
  · exact reach_87
  · exact reach_92
  · exact reach_97
  · exact reach_102
  · exact reach_107
  · exact reach_112
  · exact reach_117
  · exact reach_122
private theorem block_25_49 (q : ℕ) (hlo : 25 ≤ q) (hhi : q ≤ 49) :
    ∃ n : ℕ, T (5 * q + 2) n = 1 := by
  interval_cases q
  · exact reach_127
  · exact reach_132
  · exact reach_137
  · exact reach_142
  · exact reach_147
  · exact reach_152
  · exact reach_157
  · exact reach_162
  · exact reach_167
  · exact reach_172
  · exact reach_177
  · exact reach_182
  · exact reach_187
  · exact reach_192
  · exact reach_197
  · exact reach_202
  · exact reach_207
  · exact reach_212
  · exact reach_217
  · exact reach_222
  · exact reach_227
  · exact reach_232
  · exact reach_237
  · exact reach_242
  · exact reach_247
private theorem block_50_74 (q : ℕ) (hlo : 50 ≤ q) (hhi : q ≤ 74) :
    ∃ n : ℕ, T (5 * q + 2) n = 1 := by
  interval_cases q
  · exact reach_252
  · exact reach_257
  · exact reach_262
  · exact reach_267
  · exact reach_272
  · exact reach_277
  · exact reach_282
  · exact reach_287
  · exact reach_292
  · exact reach_297
  · exact reach_302
  · exact reach_307
  · exact reach_312
  · exact reach_317
  · exact reach_322
  · exact reach_327
  · exact reach_332
  · exact reach_337
  · exact reach_342
  · exact reach_347
  · exact reach_352
  · exact reach_357
  · exact reach_362
  · exact reach_367
  · exact reach_372
private theorem block_75_99 (q : ℕ) (hlo : 75 ≤ q) (hhi : q ≤ 99) :
    ∃ n : ℕ, T (5 * q + 2) n = 1 := by
  interval_cases q
  · exact reach_377
  · exact reach_382
  · exact reach_387
  · exact reach_392
  · exact reach_397
  · exact reach_402
  · exact reach_407
  · exact reach_412
  · exact reach_417
  · exact reach_422
  · exact reach_427
  · exact reach_432
  · exact reach_437
  · exact reach_442
  · exact reach_447
  · exact reach_452
  · exact reach_457
  · exact reach_462
  · exact reach_467
  · exact reach_472
  · exact reach_477
  · exact reach_482
  · exact reach_487
  · exact reach_492
  · exact reach_497
private theorem block_100_124 (q : ℕ) (hlo : 100 ≤ q) (hhi : q ≤ 124) :
    ∃ n : ℕ, T (5 * q + 2) n = 1 := by
  interval_cases q
  · exact reach_502
  · exact reach_507
  · exact reach_512
  · exact reach_517
  · exact reach_522
  · exact reach_527
  · exact reach_532
  · exact reach_537
  · exact reach_542
  · exact reach_547
  · exact reach_552
  · exact reach_557
  · exact reach_562
  · exact reach_567
  · exact reach_572
  · exact reach_577
  · exact reach_582
  · exact reach_587
  · exact reach_592
  · exact reach_597
  · exact reach_602
  · exact reach_607
  · exact reach_612
  · exact reach_617
  · exact reach_622
private theorem block_125_149 (q : ℕ) (hlo : 125 ≤ q) (hhi : q ≤ 149) :
    ∃ n : ℕ, T (5 * q + 2) n = 1 := by
  interval_cases q
  · exact reach_627
  · exact reach_632
  · exact reach_637
  · exact reach_642
  · exact reach_647
  · exact reach_652
  · exact reach_657
  · exact reach_662
  · exact reach_667
  · exact reach_672
  · exact reach_677
  · exact reach_682
  · exact reach_687
  · exact reach_692
  · exact reach_697
  · exact reach_702
  · exact reach_707
  · exact reach_712
  · exact reach_717
  · exact reach_722
  · exact reach_727
  · exact reach_732
  · exact reach_737
  · exact reach_742
  · exact reach_747
private theorem reach_of_le (m : ℕ) (hm : m ≤ 750) (hmod : m % 5 = 2) :
    ∃ n : ℕ, T m n = 1 := by
  have hmq : m = 5 * (m / 5) + 2 := by omega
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

def H1 : Prop := ∀ m : ℕ, 1 ≤ m → m ≤ 750 → m % 5 = 2 → ∃ n : ℕ, T m n = 1
def H2 : Prop := ∀ m : ℕ, 750 < m → m % 5 = 2 → ∃ n : ℕ, T m n = 1

theorem H1_holds : H1 := by
  intro m _ hm hmod
  exact reach_of_le m hm hmod

theorem main : H1 → H2 → OMA.R_oeis_a331272_R1.H2 := by
  intro h1 h2 m hm hmod
  rcases Nat.lt_or_ge 750 m with h | h
  · exact h2 m h hmod
  · exact h1 m hm h hmod

end OMA.R_oeis_a331272_R1_H2_R1
