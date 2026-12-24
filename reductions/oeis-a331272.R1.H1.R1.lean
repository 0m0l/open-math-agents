import OMAReductions.R_oeis_a331272_R1
import Mathlib

/-! Threshold split for H1 of oeis-a331272.R1 at m = 750.
    Proves all 150 cases with 1 ≤ m ≤ 750 and m % 5 = 1. -/

namespace OMA.R_oeis_a331272_R1_H1_R1

open OMA.S_oeis_a331272

private lemma reach_of_iter {a b k : ℕ} (h1 : f^[k] a = b) (h2 : ∃ n : ℕ, T b n = 1) :
    ∃ n : ℕ, T a n = 1 := by
  rcases h2 with ⟨n, hn⟩
  exact ⟨n + k, by unfold T at hn ⊢; rw [Function.iterate_add_apply, h1]; exact hn⟩

private theorem reach_1 : ∃ n : ℕ, T 1 n = 1 := ⟨0, rfl⟩
private theorem reach_3 : ∃ n : ℕ, T 3 n = 1 := reach_of_iter (by decide : f^[5] 3 = 1) reach_1
private theorem reach_8 : ∃ n : ℕ, T 8 n = 1 := reach_of_iter (by decide : f^[5] 8 = 3) reach_3
private theorem reach_6 : ∃ n : ℕ, T 6 n = 1 := reach_of_iter (by decide : f^[2] 6 = 8) reach_8
private theorem reach_100 : ∃ n : ℕ, T 100 n = 1 := reach_of_iter (by decide : f^[5] 100 = 1) reach_1
private theorem reach_345 : ∃ n : ℕ, T 345 n = 1 := reach_of_iter (by decide : f^[5] 345 = 100) reach_100
private theorem reach_39 : ∃ n : ℕ, T 39 n = 1 := reach_of_iter (by decide : f^[5] 39 = 345) reach_345
private theorem reach_130 : ∃ n : ℕ, T 130 n = 1 := reach_of_iter (by decide : f^[5] 130 = 39) reach_39
private theorem reach_14 : ∃ n : ℕ, T 14 n = 1 := reach_of_iter (by decide : f^[5] 14 = 130) reach_130
private theorem reach_11 : ∃ n : ℕ, T 11 n = 1 := reach_of_iter (by decide : f^[2] 11 = 14) reach_14
private theorem reach_16 : ∃ n : ℕ, T 16 n = 1 := reach_of_iter (by decide : f^[1] 16 = 100) reach_100
private theorem reach_21 : ∃ n : ℕ, T 21 n = 1 := reach_of_iter (by decide : f^[1] 21 = 130) reach_130
private theorem reach_26 : ∃ n : ℕ, T 26 n = 1 := reach_of_iter (by decide : f^[4] 26 = 39) reach_39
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
private theorem reach_46 : ∃ n : ℕ, T 46 n = 1 := reach_of_iter (by decide : f^[5] 46 = 410) reach_410
private theorem reach_31 : ∃ n : ℕ, T 31 n = 1 := reach_of_iter (by decide : f^[4] 31 = 46) reach_46
private theorem reach_27 : ∃ n : ℕ, T 27 n = 1 := reach_of_iter (by decide : f^[5] 27 = 8) reach_8
private theorem reach_93 : ∃ n : ℕ, T 93 n = 1 := reach_of_iter (by decide : f^[5] 93 = 27) reach_27
private theorem reach_320 : ∃ n : ℕ, T 320 n = 1 := reach_of_iter (by decide : f^[5] 320 = 93) reach_93
private theorem reach_36 : ∃ n : ℕ, T 36 n = 1 := reach_of_iter (by decide : f^[5] 36 = 320) reach_320
private theorem reach_250 : ∃ n : ℕ, T 250 n = 1 := reach_of_iter (by decide : f^[5] 250 = 3) reach_3
private theorem reach_41 : ∃ n : ℕ, T 41 n = 1 := reach_of_iter (by decide : f^[1] 41 = 250) reach_250
private theorem reach_310 : ∃ n : ℕ, T 310 n = 1 := reach_of_iter (by decide : f^[5] 310 = 3) reach_3
private theorem reach_51 : ∃ n : ℕ, T 51 n = 1 := reach_of_iter (by decide : f^[1] 51 = 310) reach_310
private theorem reach_56 : ∃ n : ℕ, T 56 n = 1 := reach_of_iter (by decide : f^[3] 56 = 410) reach_410
private theorem reach_107 : ∃ n : ℕ, T 107 n = 1 := reach_of_iter (by decide : f^[5] 107 = 31) reach_31
private theorem reach_370 : ∃ n : ℕ, T 370 n = 1 := reach_of_iter (by decide : f^[5] 370 = 107) reach_107
private theorem reach_61 : ∃ n : ℕ, T 61 n = 1 := reach_of_iter (by decide : f^[1] 61 = 370) reach_370
private theorem reach_66 : ∃ n : ℕ, T 66 n = 1 := reach_of_iter (by decide : f^[3] 66 = 16) reach_16
private theorem reach_71 : ∃ n : ℕ, T 71 n = 1 := reach_of_iter (by decide : f^[4] 71 = 104) reach_104
private theorem reach_194 : ∃ n : ℕ, T 194 n = 1 := reach_of_iter (by decide : f^[5] 194 = 56) reach_56
private theorem reach_670 : ∃ n : ℕ, T 670 n = 1 := reach_of_iter (by decide : f^[5] 670 = 194) reach_194
private theorem reach_76 : ∃ n : ℕ, T 76 n = 1 := reach_of_iter (by decide : f^[5] 76 = 670) reach_670
private theorem reach_1240 : ∃ n : ℕ, T 1240 n = 1 := reach_of_iter (by decide : f^[5] 1240 = 358) reach_358
private theorem reach_142 : ∃ n : ℕ, T 142 n = 1 := reach_of_iter (by decide : f^[5] 142 = 1240) reach_1240
private theorem reach_490 : ∃ n : ℕ, T 490 n = 1 := reach_of_iter (by decide : f^[5] 490 = 142) reach_142
private theorem reach_81 : ∃ n : ℕ, T 81 n = 1 := reach_of_iter (by decide : f^[1] 81 = 490) reach_490
private theorem reach_86 : ∃ n : ℕ, T 86 n = 1 := reach_of_iter (by decide : f^[2] 86 = 104) reach_104
private theorem reach_91 : ∃ n : ℕ, T 91 n = 1 := reach_of_iter (by decide : f^[5] 91 = 27) reach_27
private theorem reach_140 : ∃ n : ℕ, T 140 n = 1 := reach_of_iter (by decide : f^[5] 140 = 41) reach_41
private theorem reach_96 : ∃ n : ℕ, T 96 n = 1 := reach_of_iter (by decide : f^[4] 96 = 140) reach_140
private theorem reach_1280 : ∃ n : ℕ, T 1280 n = 1 := reach_of_iter (by decide : f^[5] 1280 = 370) reach_370
private theorem reach_147 : ∃ n : ℕ, T 147 n = 1 := reach_of_iter (by decide : f^[5] 147 = 1280) reach_1280
private theorem reach_101 : ∃ n : ℕ, T 101 n = 1 := reach_of_iter (by decide : f^[4] 101 = 147) reach_147
private theorem reach_37 : ∃ n : ℕ, T 37 n = 1 := reach_of_iter (by decide : f^[5] 37 = 11) reach_11
private theorem reach_128 : ∃ n : ℕ, T 128 n = 1 := reach_of_iter (by decide : f^[5] 128 = 37) reach_37
private theorem reach_106 : ∃ n : ℕ, T 106 n = 1 := reach_of_iter (by decide : f^[2] 106 = 128) reach_128
private theorem reach_111 : ∃ n : ℕ, T 111 n = 1 := reach_of_iter (by decide : f^[1] 111 = 670) reach_670
private theorem reach_116 : ∃ n : ℕ, T 116 n = 1 := reach_of_iter (by decide : f^[2] 116 = 140) reach_140
private theorem reach_176 : ∃ n : ℕ, T 176 n = 1 := reach_of_iter (by decide : f^[5] 176 = 51) reach_51
private theorem reach_121 : ∃ n : ℕ, T 121 n = 1 := reach_of_iter (by decide : f^[4] 121 = 176) reach_176
private theorem reach_1100 : ∃ n : ℕ, T 1100 n = 1 := reach_of_iter (by decide : f^[5] 1100 = 320) reach_320
private theorem reach_126 : ∃ n : ℕ, T 126 n = 1 := reach_of_iter (by decide : f^[5] 126 = 1100) reach_1100
private theorem reach_158 : ∃ n : ℕ, T 158 n = 1 := reach_of_iter (by decide : f^[5] 158 = 46) reach_46
private theorem reach_131 : ∃ n : ℕ, T 131 n = 1 := reach_of_iter (by decide : f^[2] 131 = 158) reach_158
private theorem reach_1185 : ∃ n : ℕ, T 1185 n = 1 := reach_of_iter (by decide : f^[5] 1185 = 345) reach_345
private theorem reach_136 : ∃ n : ℕ, T 136 n = 1 := reach_of_iter (by decide : f^[5] 136 = 1185) reach_1185
private theorem reach_141 : ∃ n : ℕ, T 141 n = 1 := reach_of_iter (by decide : f^[5] 141 = 41) reach_41
private theorem reach_146 : ∃ n : ℕ, T 146 n = 1 := reach_of_iter (by decide : f^[2] 146 = 176) reach_176
private theorem reach_263 : ∃ n : ℕ, T 263 n = 1 := reach_of_iter (by decide : f^[5] 263 = 76) reach_76
private theorem reach_910 : ∃ n : ℕ, T 910 n = 1 := reach_of_iter (by decide : f^[5] 910 = 263) reach_263
private theorem reach_151 : ∃ n : ℕ, T 151 n = 1 := reach_of_iter (by decide : f^[1] 151 = 910) reach_910
private theorem reach_1415 : ∃ n : ℕ, T 1415 n = 1 := reach_of_iter (by decide : f^[5] 1415 = 410) reach_410
private theorem reach_4910 : ∃ n : ℕ, T 4910 n = 1 := reach_of_iter (by decide : f^[5] 4910 = 1415) reach_1415
private theorem reach_567 : ∃ n : ℕ, T 567 n = 1 := reach_of_iter (by decide : f^[5] 567 = 4910) reach_4910
private theorem reach_1965 : ∃ n : ℕ, T 1965 n = 1 := reach_of_iter (by decide : f^[5] 1965 = 567) reach_567
private theorem reach_226 : ∃ n : ℕ, T 226 n = 1 := reach_of_iter (by decide : f^[5] 226 = 1965) reach_1965
private theorem reach_156 : ∃ n : ℕ, T 156 n = 1 := reach_of_iter (by decide : f^[4] 156 = 226) reach_226
private theorem reach_161 : ∃ n : ℕ, T 161 n = 1 := reach_of_iter (by decide : f^[2] 161 = 194) reach_194
private theorem reach_166 : ∃ n : ℕ, T 166 n = 1 := reach_of_iter (by decide : f^[4] 166 = 8) reach_8
private theorem reach_171 : ∃ n : ℕ, T 171 n = 1 := reach_of_iter (by decide : f^[3] 171 = 1240) reach_1240
private theorem reach_262 : ∃ n : ℕ, T 262 n = 1 := reach_of_iter (by decide : f^[5] 262 = 76) reach_76
private theorem reach_181 : ∃ n : ℕ, T 181 n = 1 := reach_of_iter (by decide : f^[4] 181 = 262) reach_262
private theorem reach_2800 : ∃ n : ℕ, T 2800 n = 1 := reach_of_iter (by decide : f^[5] 2800 = 27) reach_27
private theorem reach_323 : ∃ n : ℕ, T 323 n = 1 := reach_of_iter (by decide : f^[5] 323 = 2800) reach_2800
private theorem reach_1120 : ∃ n : ℕ, T 1120 n = 1 := reach_of_iter (by decide : f^[5] 1120 = 323) reach_323
private theorem reach_186 : ∃ n : ℕ, T 186 n = 1 := reach_of_iter (by decide : f^[1] 186 = 1120) reach_1120
private theorem reach_191 : ∃ n : ℕ, T 191 n = 1 := reach_of_iter (by decide : f^[3] 191 = 46) reach_46
private theorem reach_1420 : ∃ n : ℕ, T 1420 n = 1 := reach_of_iter (by decide : f^[5] 1420 = 410) reach_410
private theorem reach_196 : ∃ n : ℕ, T 196 n = 1 := reach_of_iter (by decide : f^[3] 196 = 1420) reach_1420
private theorem reach_1455 : ∃ n : ℕ, T 1455 n = 1 := reach_of_iter (by decide : f^[5] 1455 = 14) reach_14
private theorem reach_201 : ∃ n : ℕ, T 201 n = 1 := reach_of_iter (by decide : f^[3] 201 = 1455) reach_1455
private theorem reach_206 : ∃ n : ℕ, T 206 n = 1 := reach_of_iter (by decide : f^[1] 206 = 1240) reach_1240
private theorem reach_211 : ∃ n : ℕ, T 211 n = 1 := reach_of_iter (by decide : f^[5] 211 = 61) reach_61
private theorem reach_260 : ∃ n : ℕ, T 260 n = 1 := reach_of_iter (by decide : f^[5] 260 = 76) reach_76
private theorem reach_216 : ∃ n : ℕ, T 216 n = 1 := reach_of_iter (by decide : f^[2] 216 = 260) reach_260
private theorem reach_221 : ∃ n : ℕ, T 221 n = 1 := reach_of_iter (by decide : f^[4] 221 = 320) reach_320
private theorem reach_695 : ∃ n : ℕ, T 695 n = 1 := reach_of_iter (by decide : f^[5] 695 = 201) reach_201
private theorem reach_2410 : ∃ n : ℕ, T 2410 n = 1 := reach_of_iter (by decide : f^[5] 2410 = 695) reach_695
private theorem reach_278 : ∃ n : ℕ, T 278 n = 1 := reach_of_iter (by decide : f^[5] 278 = 2410) reach_2410
private theorem reach_231 : ∃ n : ℕ, T 231 n = 1 := reach_of_iter (by decide : f^[2] 231 = 278) reach_278
private theorem reach_236 : ∃ n : ℕ, T 236 n = 1 := reach_of_iter (by decide : f^[1] 236 = 1420) reach_1420
private theorem reach_1450 : ∃ n : ℕ, T 1450 n = 1 := reach_of_iter (by decide : f^[5] 1450 = 14) reach_14
private theorem reach_241 : ∃ n : ℕ, T 241 n = 1 := reach_of_iter (by decide : f^[1] 241 = 1450) reach_1450
private theorem reach_536 : ∃ n : ℕ, T 536 n = 1 := reach_of_iter (by decide : f^[5] 536 = 4640) reach_4640
private theorem reach_1855 : ∃ n : ℕ, T 1855 n = 1 := reach_of_iter (by decide : f^[5] 1855 = 536) reach_536
private theorem reach_214 : ∃ n : ℕ, T 214 n = 1 := reach_of_iter (by decide : f^[5] 214 = 1855) reach_1855
private theorem reach_741 : ∃ n : ℕ, T 741 n = 1 := reach_of_iter (by decide : f^[5] 741 = 214) reach_214
private theorem reach_2570 : ∃ n : ℕ, T 2570 n = 1 := reach_of_iter (by decide : f^[5] 2570 = 741) reach_741
private theorem reach_296 : ∃ n : ℕ, T 296 n = 1 := reach_of_iter (by decide : f^[5] 296 = 2570) reach_2570
private theorem reach_246 : ∃ n : ℕ, T 246 n = 1 := reach_of_iter (by decide : f^[2] 246 = 296) reach_296
private theorem reach_524 : ∃ n : ℕ, T 524 n = 1 := reach_of_iter (by decide : f^[5] 524 = 151) reach_151
private theorem reach_1815 : ∃ n : ℕ, T 1815 n = 1 := reach_of_iter (by decide : f^[5] 1815 = 524) reach_524
private theorem reach_251 : ∃ n : ℕ, T 251 n = 1 := reach_of_iter (by decide : f^[3] 251 = 1815) reach_1815
private theorem reach_256 : ∃ n : ℕ, T 256 n = 1 := reach_of_iter (by decide : f^[4] 256 = 370) reach_370
private theorem reach_784 : ∃ n : ℕ, T 784 n = 1 := reach_of_iter (by decide : f^[5] 784 = 226) reach_226
private theorem reach_2720 : ∃ n : ℕ, T 2720 n = 1 := reach_of_iter (by decide : f^[5] 2720 = 784) reach_784
private theorem reach_314 : ∃ n : ℕ, T 314 n = 1 := reach_of_iter (by decide : f^[5] 314 = 2720) reach_2720
private theorem reach_261 : ∃ n : ℕ, T 261 n = 1 := reach_of_iter (by decide : f^[2] 261 = 314) reach_314
private theorem reach_266 : ∃ n : ℕ, T 266 n = 1 := reach_of_iter (by decide : f^[2] 266 = 320) reach_320
private theorem reach_471 : ∃ n : ℕ, T 471 n = 1 := reach_of_iter (by decide : f^[5] 471 = 136) reach_136
private theorem reach_1630 : ∃ n : ℕ, T 1630 n = 1 := reach_of_iter (by decide : f^[5] 1630 = 471) reach_471
private theorem reach_271 : ∃ n : ℕ, T 271 n = 1 := reach_of_iter (by decide : f^[1] 271 = 1630) reach_1630
private theorem reach_479 : ∃ n : ℕ, T 479 n = 1 := reach_of_iter (by decide : f^[5] 479 = 140) reach_140
private theorem reach_1660 : ∃ n : ℕ, T 1660 n = 1 := reach_of_iter (by decide : f^[5] 1660 = 479) reach_479
private theorem reach_276 : ∃ n : ℕ, T 276 n = 1 := reach_of_iter (by decide : f^[1] 276 = 1660) reach_1660
private theorem reach_508 : ∃ n : ℕ, T 508 n = 1 := reach_of_iter (by decide : f^[5] 508 = 147) reach_147
private theorem reach_1760 : ∃ n : ℕ, T 1760 n = 1 := reach_of_iter (by decide : f^[5] 1760 = 508) reach_508
private theorem reach_203 : ∃ n : ℕ, T 203 n = 1 := reach_of_iter (by decide : f^[5] 203 = 1760) reach_1760
private theorem reach_704 : ∃ n : ℕ, T 704 n = 1 := reach_of_iter (by decide : f^[5] 704 = 203) reach_203
private theorem reach_2440 : ∃ n : ℕ, T 2440 n = 1 := reach_of_iter (by decide : f^[5] 2440 = 704) reach_704
private theorem reach_281 : ∃ n : ℕ, T 281 n = 1 := reach_of_iter (by decide : f^[5] 281 = 2440) reach_2440
private theorem reach_3580 : ∃ n : ℕ, T 3580 n = 1 := reach_of_iter (by decide : f^[5] 3580 = 1035) reach_1035
private theorem reach_413 : ∃ n : ℕ, T 413 n = 1 := reach_of_iter (by decide : f^[5] 413 = 3580) reach_3580
private theorem reach_286 : ∃ n : ℕ, T 286 n = 1 := reach_of_iter (by decide : f^[4] 286 = 413) reach_413
private theorem reach_291 : ∃ n : ℕ, T 291 n = 1 := reach_of_iter (by decide : f^[4] 291 = 14) reach_14
private theorem reach_2175 : ∃ n : ℕ, T 2175 n = 1 := reach_of_iter (by decide : f^[5] 2175 = 21) reach_21
private theorem reach_301 : ∃ n : ℕ, T 301 n = 1 := reach_of_iter (by decide : f^[3] 301 = 2175) reach_2175
private theorem reach_766 : ∃ n : ℕ, T 766 n = 1 := reach_of_iter (by decide : f^[5] 766 = 221) reach_221
private theorem reach_2655 : ∃ n : ℕ, T 2655 n = 1 := reach_of_iter (by decide : f^[5] 2655 = 766) reach_766
private theorem reach_306 : ∃ n : ℕ, T 306 n = 1 := reach_of_iter (by decide : f^[5] 306 = 2655) reach_2655
private theorem reach_3885 : ∃ n : ℕ, T 3885 n = 1 := reach_of_iter (by decide : f^[5] 3885 = 1120) reach_1120
private theorem reach_449 : ∃ n : ℕ, T 449 n = 1 := reach_of_iter (by decide : f^[5] 449 = 3885) reach_3885
private theorem reach_311 : ∃ n : ℕ, T 311 n = 1 := reach_of_iter (by decide : f^[4] 311 = 449) reach_449
private theorem reach_316 : ∃ n : ℕ, T 316 n = 1 := reach_of_iter (by decide : f^[3] 316 = 76) reach_76
private theorem reach_321 : ∃ n : ℕ, T 321 n = 1 := reach_of_iter (by decide : f^[2] 321 = 386) reach_386
private theorem reach_326 : ∃ n : ℕ, T 326 n = 1 := reach_of_iter (by decide : f^[4] 326 = 471) reach_471
private theorem reach_12375 : ∃ n : ℕ, T 12375 n = 1 := reach_of_iter (by decide : f^[5] 12375 = 119) reach_119
private theorem reach_1431 : ∃ n : ℕ, T 1431 n = 1 := reach_of_iter (by decide : f^[5] 1431 = 12375) reach_12375
private theorem reach_4965 : ∃ n : ℕ, T 4965 n = 1 := reach_of_iter (by decide : f^[5] 4965 = 1431) reach_1431
private theorem reach_574 : ∃ n : ℕ, T 574 n = 1 := reach_of_iter (by decide : f^[5] 574 = 4965) reach_4965
private theorem reach_1990 : ∃ n : ℕ, T 1990 n = 1 := reach_of_iter (by decide : f^[5] 1990 = 574) reach_574
private theorem reach_331 : ∃ n : ℕ, T 331 n = 1 := reach_of_iter (by decide : f^[1] 331 = 1990) reach_1990
private theorem reach_485 : ∃ n : ℕ, T 485 n = 1 := reach_of_iter (by decide : f^[5] 485 = 141) reach_141
private theorem reach_336 : ∃ n : ℕ, T 336 n = 1 := reach_of_iter (by decide : f^[4] 336 = 485) reach_485
private theorem reach_341 : ∃ n : ℕ, T 341 n = 1 := reach_of_iter (by decide : f^[2] 341 = 410) reach_410
private theorem reach_346 : ∃ n : ℕ, T 346 n = 1 := reach_of_iter (by decide : f^[5] 346 = 100) reach_100
private theorem reach_365 : ∃ n : ℕ, T 365 n = 1 := reach_of_iter (by decide : f^[5] 365 = 106) reach_106
private theorem reach_1265 : ∃ n : ℕ, T 1265 n = 1 := reach_of_iter (by decide : f^[5] 1265 = 365) reach_365
private theorem reach_4390 : ∃ n : ℕ, T 4390 n = 1 := reach_of_iter (by decide : f^[5] 4390 = 1265) reach_1265
private theorem reach_507 : ∃ n : ℕ, T 507 n = 1 := reach_of_iter (by decide : f^[5] 507 = 4390) reach_4390
private theorem reach_351 : ∃ n : ℕ, T 351 n = 1 := reach_of_iter (by decide : f^[4] 351 = 507) reach_507
private theorem reach_356 : ∃ n : ℕ, T 356 n = 1 := reach_of_iter (by decide : f^[3] 356 = 2570) reach_2570
private theorem reach_9375 : ∃ n : ℕ, T 9375 n = 1 := reach_of_iter (by decide : f^[5] 9375 = 3) reach_3
private theorem reach_1084 : ∃ n : ℕ, T 1084 n = 1 := reach_of_iter (by decide : f^[5] 1084 = 9375) reach_9375
private theorem reach_3760 : ∃ n : ℕ, T 3760 n = 1 := reach_of_iter (by decide : f^[5] 3760 = 1084) reach_1084
private theorem reach_434 : ∃ n : ℕ, T 434 n = 1 := reach_of_iter (by decide : f^[5] 434 = 3760) reach_3760
private theorem reach_361 : ∃ n : ℕ, T 361 n = 1 := reach_of_iter (by decide : f^[2] 361 = 434) reach_434
private theorem reach_366 : ∃ n : ℕ, T 366 n = 1 := reach_of_iter (by decide : f^[5] 366 = 106) reach_106
private theorem reach_371 : ∃ n : ℕ, T 371 n = 1 := reach_of_iter (by decide : f^[4] 371 = 536) reach_536
private theorem reach_783 : ∃ n : ℕ, T 783 n = 1 := reach_of_iter (by decide : f^[5] 783 = 226) reach_226
private theorem reach_2715 : ∃ n : ℕ, T 2715 n = 1 := reach_of_iter (by decide : f^[5] 2715 = 783) reach_783
private theorem reach_376 : ∃ n : ℕ, T 376 n = 1 := reach_of_iter (by decide : f^[3] 376 = 2715) reach_2715
private theorem reach_2750 : ∃ n : ℕ, T 2750 n = 1 := reach_of_iter (by decide : f^[5] 2750 = 27) reach_27
private theorem reach_381 : ∃ n : ℕ, T 381 n = 1 := reach_of_iter (by decide : f^[3] 381 = 2750) reach_2750
private theorem reach_470 : ∃ n : ℕ, T 470 n = 1 := reach_of_iter (by decide : f^[5] 470 = 136) reach_136
private theorem reach_391 : ∃ n : ℕ, T 391 n = 1 := reach_of_iter (by decide : f^[2] 391 = 470) reach_470
private theorem reach_825 : ∃ n : ℕ, T 825 n = 1 := reach_of_iter (by decide : f^[5] 825 = 8) reach_8
private theorem reach_2860 : ∃ n : ℕ, T 2860 n = 1 := reach_of_iter (by decide : f^[5] 2860 = 825) reach_825
private theorem reach_396 : ∃ n : ℕ, T 396 n = 1 := reach_of_iter (by decide : f^[3] 396 = 2860) reach_2860
private theorem reach_401 : ∃ n : ℕ, T 401 n = 1 := reach_of_iter (by decide : f^[1] 401 = 2410) reach_2410
private theorem reach_406 : ∃ n : ℕ, T 406 n = 1 := reach_of_iter (by decide : f^[1] 406 = 2440) reach_2440
private theorem reach_593 : ∃ n : ℕ, T 593 n = 1 := reach_of_iter (by decide : f^[5] 593 = 171) reach_171
private theorem reach_411 : ∃ n : ℕ, T 411 n = 1 := reach_of_iter (by decide : f^[4] 411 = 593) reach_593
private theorem reach_416 : ∃ n : ℕ, T 416 n = 1 := reach_of_iter (by decide : f^[3] 416 = 100) reach_100
private theorem reach_506 : ∃ n : ℕ, T 506 n = 1 := reach_of_iter (by decide : f^[5] 506 = 146) reach_146
private theorem reach_421 : ∃ n : ℕ, T 421 n = 1 := reach_of_iter (by decide : f^[2] 421 = 506) reach_506
private theorem reach_740 : ∃ n : ℕ, T 740 n = 1 := reach_of_iter (by decide : f^[5] 740 = 214) reach_214
private theorem reach_2560 : ∃ n : ℕ, T 2560 n = 1 := reach_of_iter (by decide : f^[5] 2560 = 740) reach_740
private theorem reach_426 : ∃ n : ℕ, T 426 n = 1 := reach_of_iter (by decide : f^[1] 426 = 2560) reach_2560
private theorem reach_431 : ∃ n : ℕ, T 431 n = 1 := reach_of_iter (by decide : f^[1] 431 = 2590) reach_2590
private theorem reach_436 : ∃ n : ℕ, T 436 n = 1 := reach_of_iter (by decide : f^[2] 436 = 524) reach_524
private theorem reach_441 : ∃ n : ℕ, T 441 n = 1 := reach_of_iter (by decide : f^[3] 441 = 106) reach_106
private theorem reach_446 : ∃ n : ℕ, T 446 n = 1 := reach_of_iter (by decide : f^[2] 446 = 536) reach_536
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
private theorem reach_451 : ∃ n : ℕ, T 451 n = 1 := reach_of_iter (by decide : f^[5] 451 = 3910) reach_3910
private theorem reach_548 : ∃ n : ℕ, T 548 n = 1 := reach_of_iter (by decide : f^[5] 548 = 158) reach_158
private theorem reach_456 : ∃ n : ℕ, T 456 n = 1 := reach_of_iter (by decide : f^[2] 456 = 548) reach_548
private theorem reach_133 : ∃ n : ℕ, T 133 n = 1 := reach_of_iter (by decide : f^[5] 133 = 39) reach_39
private theorem reach_461 : ∃ n : ℕ, T 461 n = 1 := reach_of_iter (by decide : f^[5] 461 = 133) reach_133
private theorem reach_466 : ∃ n : ℕ, T 466 n = 1 := reach_of_iter (by decide : f^[1] 466 = 2800) reach_2800
private theorem reach_476 : ∃ n : ℕ, T 476 n = 1 := reach_of_iter (by decide : f^[1] 476 = 2860) reach_2860
private theorem reach_833 : ∃ n : ℕ, T 833 n = 1 := reach_of_iter (by decide : f^[5] 833 = 8) reach_8
private theorem reach_2890 : ∃ n : ℕ, T 2890 n = 1 := reach_of_iter (by decide : f^[5] 2890 = 833) reach_833
private theorem reach_481 : ∃ n : ℕ, T 481 n = 1 := reach_of_iter (by decide : f^[1] 481 = 2890) reach_2890
private theorem reach_26125 : ∃ n : ℕ, T 26125 n = 1 := reach_of_iter (by decide : f^[5] 26125 = 251) reach_251
private theorem reach_3023 : ∃ n : ℕ, T 3023 n = 1 := reach_of_iter (by decide : f^[5] 3023 = 26125) reach_26125
private theorem reach_10495 : ∃ n : ℕ, T 10495 n = 1 := reach_of_iter (by decide : f^[5] 10495 = 3023) reach_3023
private theorem reach_1214 : ∃ n : ℕ, T 1214 n = 1 := reach_of_iter (by decide : f^[5] 1214 = 10495) reach_10495
private theorem reach_4210 : ∃ n : ℕ, T 4210 n = 1 := reach_of_iter (by decide : f^[5] 4210 = 1214) reach_1214
private theorem reach_486 : ∃ n : ℕ, T 486 n = 1 := reach_of_iter (by decide : f^[5] 486 = 4210) reach_4210
private theorem reach_491 : ∃ n : ℕ, T 491 n = 1 := reach_of_iter (by decide : f^[5] 491 = 142) reach_142
private theorem reach_496 : ∃ n : ℕ, T 496 n = 1 := reach_of_iter (by decide : f^[3] 496 = 3580) reach_3580
private theorem reach_3225 : ∃ n : ℕ, T 3225 n = 1 := reach_of_iter (by decide : f^[5] 3225 = 31) reach_31
private theorem reach_11185 : ∃ n : ℕ, T 11185 n = 1 := reach_of_iter (by decide : f^[5] 11185 = 3225) reach_3225
private theorem reach_1294 : ∃ n : ℕ, T 1294 n = 1 := reach_of_iter (by decide : f^[5] 1294 = 11185) reach_11185
private theorem reach_4490 : ∃ n : ℕ, T 4490 n = 1 := reach_of_iter (by decide : f^[5] 4490 = 1294) reach_1294
private theorem reach_15585 : ∃ n : ℕ, T 15585 n = 1 := reach_of_iter (by decide : f^[5] 15585 = 4490) reach_4490
private theorem reach_1803 : ∃ n : ℕ, T 1803 n = 1 := reach_of_iter (by decide : f^[5] 1803 = 15585) reach_15585
private theorem reach_6255 : ∃ n : ℕ, T 6255 n = 1 := reach_of_iter (by decide : f^[5] 6255 = 1803) reach_1803
private theorem reach_723 : ∃ n : ℕ, T 723 n = 1 := reach_of_iter (by decide : f^[5] 723 = 6255) reach_6255
private theorem reach_501 : ∃ n : ℕ, T 501 n = 1 := reach_of_iter (by decide : f^[4] 501 = 723) reach_723
private theorem reach_4425 : ∃ n : ℕ, T 4425 n = 1 := reach_of_iter (by decide : f^[5] 4425 = 1280) reach_1280
private theorem reach_511 : ∃ n : ℕ, T 511 n = 1 := reach_of_iter (by decide : f^[5] 511 = 4425) reach_4425
private theorem reach_895 : ∃ n : ℕ, T 895 n = 1 := reach_of_iter (by decide : f^[5] 895 = 260) reach_260
private theorem reach_3100 : ∃ n : ℕ, T 3100 n = 1 := reach_of_iter (by decide : f^[5] 3100 = 895) reach_895
private theorem reach_516 : ∃ n : ℕ, T 516 n = 1 := reach_of_iter (by decide : f^[1] 516 = 3100) reach_3100
private theorem reach_521 : ∃ n : ℕ, T 521 n = 1 := reach_of_iter (by decide : f^[3] 521 = 3760) reach_3760
private theorem reach_10825 : ∃ n : ℕ, T 10825 n = 1 := reach_of_iter (by decide : f^[5] 10825 = 104) reach_104
private theorem reach_1252 : ∃ n : ℕ, T 1252 n = 1 := reach_of_iter (by decide : f^[5] 1252 = 10825) reach_10825
private theorem reach_4345 : ∃ n : ℕ, T 4345 n = 1 := reach_of_iter (by decide : f^[5] 4345 = 1252) reach_1252
private theorem reach_502 : ∃ n : ℕ, T 502 n = 1 := reach_of_iter (by decide : f^[5] 502 = 4345) reach_4345
private theorem reach_1742 : ∃ n : ℕ, T 1742 n = 1 := reach_of_iter (by decide : f^[5] 1742 = 502) reach_502
private theorem reach_6045 : ∃ n : ℕ, T 6045 n = 1 := reach_of_iter (by decide : f^[5] 6045 = 1742) reach_1742
private theorem reach_699 : ∃ n : ℕ, T 699 n = 1 := reach_of_iter (by decide : f^[5] 699 = 6045) reach_6045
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
private theorem reach_526 : ∃ n : ℕ, T 526 n = 1 := reach_of_iter (by decide : f^[4] 526 = 759) reach_759
private theorem reach_531 : ∃ n : ℕ, T 531 n = 1 := reach_of_iter (by decide : f^[4] 531 = 766) reach_766
private theorem reach_541 : ∃ n : ℕ, T 541 n = 1 := reach_of_iter (by decide : f^[3] 541 = 130) reach_130
private theorem reach_6820 : ∃ n : ℕ, T 6820 n = 1 := reach_of_iter (by decide : f^[5] 6820 = 1965) reach_1965
private theorem reach_788 : ∃ n : ℕ, T 788 n = 1 := reach_of_iter (by decide : f^[5] 788 = 6820) reach_6820
private theorem reach_546 : ∃ n : ℕ, T 546 n = 1 := reach_of_iter (by decide : f^[4] 546 = 788) reach_788
private theorem reach_662 : ∃ n : ℕ, T 662 n = 1 := reach_of_iter (by decide : f^[5] 662 = 191) reach_191
private theorem reach_551 : ∃ n : ℕ, T 551 n = 1 := reach_of_iter (by decide : f^[2] 551 = 662) reach_662
private theorem reach_1666 : ∃ n : ℕ, T 1666 n = 1 := reach_of_iter (by decide : f^[5] 1666 = 16) reach_16
private theorem reach_5780 : ∃ n : ℕ, T 5780 n = 1 := reach_of_iter (by decide : f^[5] 5780 = 1666) reach_1666
private theorem reach_668 : ∃ n : ℕ, T 668 n = 1 := reach_of_iter (by decide : f^[5] 668 = 5780) reach_5780
private theorem reach_556 : ∃ n : ℕ, T 556 n = 1 := reach_of_iter (by decide : f^[2] 556 = 668) reach_668
private theorem reach_5830 : ∃ n : ℕ, T 5830 n = 1 := reach_of_iter (by decide : f^[5] 5830 = 56) reach_56
private theorem reach_674 : ∃ n : ℕ, T 674 n = 1 := reach_of_iter (by decide : f^[5] 674 = 5830) reach_5830
private theorem reach_561 : ∃ n : ℕ, T 561 n = 1 := reach_of_iter (by decide : f^[2] 561 = 674) reach_674
private theorem reach_566 : ∃ n : ℕ, T 566 n = 1 := reach_of_iter (by decide : f^[3] 566 = 136) reach_136
private theorem reach_1187 : ∃ n : ℕ, T 1187 n = 1 := reach_of_iter (by decide : f^[5] 1187 = 345) reach_345
private theorem reach_4120 : ∃ n : ℕ, T 4120 n = 1 := reach_of_iter (by decide : f^[5] 4120 = 1187) reach_1187
private theorem reach_571 : ∃ n : ℕ, T 571 n = 1 := reach_of_iter (by decide : f^[3] 571 = 4120) reach_4120
private theorem reach_576 : ∃ n : ℕ, T 576 n = 1 := reach_of_iter (by decide : f^[2] 576 = 692) reach_692
private theorem reach_5030 : ∃ n : ℕ, T 5030 n = 1 := reach_of_iter (by decide : f^[5] 5030 = 1450) reach_1450
private theorem reach_581 : ∃ n : ℕ, T 581 n = 1 := reach_of_iter (by decide : f^[5] 581 = 5030) reach_5030
private theorem reach_586 : ∃ n : ℕ, T 586 n = 1 := reach_of_iter (by decide : f^[2] 586 = 704) reach_704
private theorem reach_591 : ∃ n : ℕ, T 591 n = 1 := reach_of_iter (by decide : f^[3] 591 = 142) reach_142
private theorem reach_596 : ∃ n : ℕ, T 596 n = 1 := reach_of_iter (by decide : f^[1] 596 = 3580) reach_3580
private theorem reach_867 : ∃ n : ℕ, T 867 n = 1 := reach_of_iter (by decide : f^[5] 867 = 250) reach_250
private theorem reach_601 : ∃ n : ℕ, T 601 n = 1 := reach_of_iter (by decide : f^[4] 601 = 867) reach_867
private theorem reach_3887 : ∃ n : ℕ, T 3887 n = 1 := reach_of_iter (by decide : f^[5] 3887 = 1120) reach_1120
private theorem reach_13495 : ∃ n : ℕ, T 13495 n = 1 := reach_of_iter (by decide : f^[5] 13495 = 3887) reach_3887
private theorem reach_46850 : ∃ n : ℕ, T 46850 n = 1 := reach_of_iter (by decide : f^[5] 46850 = 13495) reach_13495
private theorem reach_5421 : ∃ n : ℕ, T 5421 n = 1 := reach_of_iter (by decide : f^[5] 5421 = 46850) reach_46850
private theorem reach_18820 : ∃ n : ℕ, T 18820 n = 1 := reach_of_iter (by decide : f^[5] 18820 = 5421) reach_5421
private theorem reach_2177 : ∃ n : ℕ, T 2177 n = 1 := reach_of_iter (by decide : f^[5] 2177 = 18820) reach_18820
private theorem reach_7555 : ∃ n : ℕ, T 7555 n = 1 := reach_of_iter (by decide : f^[5] 7555 = 2177) reach_2177
private theorem reach_874 : ∃ n : ℕ, T 874 n = 1 := reach_of_iter (by decide : f^[5] 874 = 7555) reach_7555
private theorem reach_606 : ∃ n : ℕ, T 606 n = 1 := reach_of_iter (by decide : f^[4] 606 = 874) reach_874
private theorem reach_6350 : ∃ n : ℕ, T 6350 n = 1 := reach_of_iter (by decide : f^[5] 6350 = 61) reach_61
private theorem reach_734 : ∃ n : ℕ, T 734 n = 1 := reach_of_iter (by decide : f^[5] 734 = 6350) reach_6350
private theorem reach_611 : ∃ n : ℕ, T 611 n = 1 := reach_of_iter (by decide : f^[2] 611 = 734) reach_734
private theorem reach_616 : ∃ n : ℕ, T 616 n = 1 := reach_of_iter (by decide : f^[2] 616 = 740) reach_740
private theorem reach_11175 : ∃ n : ℕ, T 11175 n = 1 := reach_of_iter (by decide : f^[5] 11175 = 3225) reach_3225
private theorem reach_1292 : ∃ n : ℕ, T 1292 n = 1 := reach_of_iter (by decide : f^[5] 1292 = 11175) reach_11175
private theorem reach_4480 : ∃ n : ℕ, T 4480 n = 1 := reach_of_iter (by decide : f^[5] 4480 = 1292) reach_1292
private theorem reach_621 : ∃ n : ℕ, T 621 n = 1 := reach_of_iter (by decide : f^[3] 621 = 4480) reach_4480
private theorem reach_626 : ∃ n : ℕ, T 626 n = 1 := reach_of_iter (by decide : f^[1] 626 = 3760) reach_3760
private theorem reach_631 : ∃ n : ℕ, T 631 n = 1 := reach_of_iter (by decide : f^[4] 631 = 910) reach_910
private theorem reach_1322 : ∃ n : ℕ, T 1322 n = 1 := reach_of_iter (by decide : f^[5] 1322 = 381) reach_381
private theorem reach_4585 : ∃ n : ℕ, T 4585 n = 1 := reach_of_iter (by decide : f^[5] 4585 = 1322) reach_1322
private theorem reach_636 : ∃ n : ℕ, T 636 n = 1 := reach_of_iter (by decide : f^[3] 636 = 4585) reach_4585
private theorem reach_3850 : ∃ n : ℕ, T 3850 n = 1 := reach_of_iter (by decide : f^[5] 3850 = 37) reach_37
private theorem reach_641 : ∃ n : ℕ, T 641 n = 1 := reach_of_iter (by decide : f^[1] 641 = 3850) reach_3850
private theorem reach_9675 : ∃ n : ℕ, T 9675 n = 1 := reach_of_iter (by decide : f^[5] 9675 = 93) reach_93
private theorem reach_1119 : ∃ n : ℕ, T 1119 n = 1 := reach_of_iter (by decide : f^[5] 1119 = 9675) reach_9675
private theorem reach_3880 : ∃ n : ℕ, T 3880 n = 1 := reach_of_iter (by decide : f^[5] 3880 = 1119) reach_1119
private theorem reach_646 : ∃ n : ℕ, T 646 n = 1 := reach_of_iter (by decide : f^[1] 646 = 3880) reach_3880
private theorem reach_651 : ∃ n : ℕ, T 651 n = 1 := reach_of_iter (by decide : f^[1] 651 = 3910) reach_3910
private theorem reach_656 : ∃ n : ℕ, T 656 n = 1 := reach_of_iter (by decide : f^[2] 656 = 788) reach_788
private theorem reach_6105 : ∃ n : ℕ, T 6105 n = 1 := reach_of_iter (by decide : f^[5] 6105 = 1760) reach_1760
private theorem reach_21195 : ∃ n : ℕ, T 21195 n = 1 := reach_of_iter (by decide : f^[5] 21195 = 6105) reach_6105
private theorem reach_2452 : ∃ n : ℕ, T 2452 n = 1 := reach_of_iter (by decide : f^[5] 2452 = 21195) reach_21195
private theorem reach_8510 : ∃ n : ℕ, T 8510 n = 1 := reach_of_iter (by decide : f^[5] 8510 = 2452) reach_2452
private theorem reach_29545 : ∃ n : ℕ, T 29545 n = 1 := reach_of_iter (by decide : f^[5] 29545 = 8510) reach_8510
private theorem reach_3419 : ∃ n : ℕ, T 3419 n = 1 := reach_of_iter (by decide : f^[5] 3419 = 29545) reach_29545
private theorem reach_11870 : ∃ n : ℕ, T 11870 n = 1 := reach_of_iter (by decide : f^[5] 11870 = 3419) reach_3419
private theorem reach_1373 : ∃ n : ℕ, T 1373 n = 1 := reach_of_iter (by decide : f^[5] 1373 = 11870) reach_11870
private theorem reach_4765 : ∃ n : ℕ, T 4765 n = 1 := reach_of_iter (by decide : f^[5] 4765 = 1373) reach_1373
private theorem reach_661 : ∃ n : ℕ, T 661 n = 1 := reach_of_iter (by decide : f^[3] 661 = 4765) reach_4765
private theorem reach_4000 : ∃ n : ℕ, T 4000 n = 1 := reach_of_iter (by decide : f^[5] 4000 = 39) reach_39
private theorem reach_666 : ∃ n : ℕ, T 666 n = 1 := reach_of_iter (by decide : f^[1] 666 = 4000) reach_4000
private theorem reach_279 : ∃ n : ℕ, T 279 n = 1 := reach_of_iter (by decide : f^[5] 279 = 81) reach_81
private theorem reach_968 : ∃ n : ℕ, T 968 n = 1 := reach_of_iter (by decide : f^[5] 968 = 279) reach_279
private theorem reach_671 : ∃ n : ℕ, T 671 n = 1 := reach_of_iter (by decide : f^[4] 671 = 968) reach_968
private theorem reach_4060 : ∃ n : ℕ, T 4060 n = 1 := reach_of_iter (by decide : f^[5] 4060 = 39) reach_39
private theorem reach_676 : ∃ n : ℕ, T 676 n = 1 := reach_of_iter (by decide : f^[1] 676 = 4060) reach_4060
private theorem reach_681 : ∃ n : ℕ, T 681 n = 1 := reach_of_iter (by decide : f^[3] 681 = 4910) reach_4910
private theorem reach_686 : ∃ n : ℕ, T 686 n = 1 := reach_of_iter (by decide : f^[1] 686 = 4120) reach_4120
private theorem reach_691 : ∃ n : ℕ, T 691 n = 1 := reach_of_iter (by decide : f^[3] 691 = 166) reach_166
private theorem reach_836 : ∃ n : ℕ, T 836 n = 1 := reach_of_iter (by decide : f^[5] 836 = 241) reach_241
private theorem reach_696 : ∃ n : ℕ, T 696 n = 1 := reach_of_iter (by decide : f^[2] 696 = 836) reach_836
private theorem reach_701 : ∃ n : ℕ, T 701 n = 1 := reach_of_iter (by decide : f^[1] 701 = 4210) reach_4210
private theorem reach_15225 : ∃ n : ℕ, T 15225 n = 1 := reach_of_iter (by decide : f^[5] 15225 = 4390) reach_4390
private theorem reach_1761 : ∃ n : ℕ, T 1761 n = 1 := reach_of_iter (by decide : f^[5] 1761 = 15225) reach_15225
private theorem reach_6110 : ∃ n : ℕ, T 6110 n = 1 := reach_of_iter (by decide : f^[5] 6110 = 1761) reach_1761
private theorem reach_706 : ∃ n : ℕ, T 706 n = 1 := reach_of_iter (by decide : f^[5] 706 = 6110) reach_6110
private theorem reach_4270 : ∃ n : ℕ, T 4270 n = 1 := reach_of_iter (by decide : f^[5] 4270 = 41) reach_41
private theorem reach_711 : ∃ n : ℕ, T 711 n = 1 := reach_of_iter (by decide : f^[1] 711 = 4270) reach_4270
private theorem reach_716 : ∃ n : ℕ, T 716 n = 1 := reach_of_iter (by decide : f^[4] 716 = 1035) reach_1035
private theorem reach_866 : ∃ n : ℕ, T 866 n = 1 := reach_of_iter (by decide : f^[5] 866 = 250) reach_250
private theorem reach_721 : ∃ n : ℕ, T 721 n = 1 := reach_of_iter (by decide : f^[2] 721 = 866) reach_866
private theorem reach_902 : ∃ n : ℕ, T 902 n = 1 := reach_of_iter (by decide : f^[5] 902 = 260) reach_260
private theorem reach_3131 : ∃ n : ℕ, T 3131 n = 1 := reach_of_iter (by decide : f^[5] 3131 = 902) reach_902
private theorem reach_10870 : ∃ n : ℕ, T 10870 n = 1 := reach_of_iter (by decide : f^[5] 10870 = 3131) reach_3131
private theorem reach_1257 : ∃ n : ℕ, T 1257 n = 1 := reach_of_iter (by decide : f^[5] 1257 = 10870) reach_10870
private theorem reach_4360 : ∃ n : ℕ, T 4360 n = 1 := reach_of_iter (by decide : f^[5] 4360 = 1257) reach_1257
private theorem reach_726 : ∃ n : ℕ, T 726 n = 1 := reach_of_iter (by decide : f^[1] 726 = 4360) reach_4360
private theorem reach_731 : ∃ n : ℕ, T 731 n = 1 := reach_of_iter (by decide : f^[1] 731 = 4390) reach_4390
private theorem reach_1529 : ∃ n : ℕ, T 1529 n = 1 := reach_of_iter (by decide : f^[5] 1529 = 441) reach_441
private theorem reach_5305 : ∃ n : ℕ, T 5305 n = 1 := reach_of_iter (by decide : f^[5] 5305 = 1529) reach_1529
private theorem reach_736 : ∃ n : ℕ, T 736 n = 1 := reach_of_iter (by decide : f^[3] 736 = 5305) reach_5305
private theorem reach_746 : ∃ n : ℕ, T 746 n = 1 := reach_of_iter (by decide : f^[1] 746 = 4480) reach_4480
private theorem block_0_24 (q : ℕ) (hlo : 0 ≤ q) (hhi : q ≤ 24) :
    ∃ n : ℕ, T (5 * q + 1) n = 1 := by
  interval_cases q
  · exact reach_1
  · exact reach_6
  · exact reach_11
  · exact reach_16
  · exact reach_21
  · exact reach_26
  · exact reach_31
  · exact reach_36
  · exact reach_41
  · exact reach_46
  · exact reach_51
  · exact reach_56
  · exact reach_61
  · exact reach_66
  · exact reach_71
  · exact reach_76
  · exact reach_81
  · exact reach_86
  · exact reach_91
  · exact reach_96
  · exact reach_101
  · exact reach_106
  · exact reach_111
  · exact reach_116
  · exact reach_121
private theorem block_25_49 (q : ℕ) (hlo : 25 ≤ q) (hhi : q ≤ 49) :
    ∃ n : ℕ, T (5 * q + 1) n = 1 := by
  interval_cases q
  · exact reach_126
  · exact reach_131
  · exact reach_136
  · exact reach_141
  · exact reach_146
  · exact reach_151
  · exact reach_156
  · exact reach_161
  · exact reach_166
  · exact reach_171
  · exact reach_176
  · exact reach_181
  · exact reach_186
  · exact reach_191
  · exact reach_196
  · exact reach_201
  · exact reach_206
  · exact reach_211
  · exact reach_216
  · exact reach_221
  · exact reach_226
  · exact reach_231
  · exact reach_236
  · exact reach_241
  · exact reach_246
private theorem block_50_74 (q : ℕ) (hlo : 50 ≤ q) (hhi : q ≤ 74) :
    ∃ n : ℕ, T (5 * q + 1) n = 1 := by
  interval_cases q
  · exact reach_251
  · exact reach_256
  · exact reach_261
  · exact reach_266
  · exact reach_271
  · exact reach_276
  · exact reach_281
  · exact reach_286
  · exact reach_291
  · exact reach_296
  · exact reach_301
  · exact reach_306
  · exact reach_311
  · exact reach_316
  · exact reach_321
  · exact reach_326
  · exact reach_331
  · exact reach_336
  · exact reach_341
  · exact reach_346
  · exact reach_351
  · exact reach_356
  · exact reach_361
  · exact reach_366
  · exact reach_371
private theorem block_75_99 (q : ℕ) (hlo : 75 ≤ q) (hhi : q ≤ 99) :
    ∃ n : ℕ, T (5 * q + 1) n = 1 := by
  interval_cases q
  · exact reach_376
  · exact reach_381
  · exact reach_386
  · exact reach_391
  · exact reach_396
  · exact reach_401
  · exact reach_406
  · exact reach_411
  · exact reach_416
  · exact reach_421
  · exact reach_426
  · exact reach_431
  · exact reach_436
  · exact reach_441
  · exact reach_446
  · exact reach_451
  · exact reach_456
  · exact reach_461
  · exact reach_466
  · exact reach_471
  · exact reach_476
  · exact reach_481
  · exact reach_486
  · exact reach_491
  · exact reach_496
private theorem block_100_124 (q : ℕ) (hlo : 100 ≤ q) (hhi : q ≤ 124) :
    ∃ n : ℕ, T (5 * q + 1) n = 1 := by
  interval_cases q
  · exact reach_501
  · exact reach_506
  · exact reach_511
  · exact reach_516
  · exact reach_521
  · exact reach_526
  · exact reach_531
  · exact reach_536
  · exact reach_541
  · exact reach_546
  · exact reach_551
  · exact reach_556
  · exact reach_561
  · exact reach_566
  · exact reach_571
  · exact reach_576
  · exact reach_581
  · exact reach_586
  · exact reach_591
  · exact reach_596
  · exact reach_601
  · exact reach_606
  · exact reach_611
  · exact reach_616
  · exact reach_621
private theorem block_125_149 (q : ℕ) (hlo : 125 ≤ q) (hhi : q ≤ 149) :
    ∃ n : ℕ, T (5 * q + 1) n = 1 := by
  interval_cases q
  · exact reach_626
  · exact reach_631
  · exact reach_636
  · exact reach_641
  · exact reach_646
  · exact reach_651
  · exact reach_656
  · exact reach_661
  · exact reach_666
  · exact reach_671
  · exact reach_676
  · exact reach_681
  · exact reach_686
  · exact reach_691
  · exact reach_696
  · exact reach_701
  · exact reach_706
  · exact reach_711
  · exact reach_716
  · exact reach_721
  · exact reach_726
  · exact reach_731
  · exact reach_736
  · exact reach_741
  · exact reach_746
private theorem reach_of_le (m : ℕ) (hm : m ≤ 750) (hmod : m % 5 = 1) :
    ∃ n : ℕ, T m n = 1 := by
  have hmq : m = 5 * (m / 5) + 1 := by omega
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

def H1 : Prop := ∀ m : ℕ, 1 ≤ m → m ≤ 750 → m % 5 = 1 → ∃ n : ℕ, T m n = 1
def H2 : Prop := ∀ m : ℕ, 750 < m → m % 5 = 1 → ∃ n : ℕ, T m n = 1

theorem H1_holds : H1 := by
  intro m _ hm hmod
  exact reach_of_le m hm hmod

theorem main : H1 → H2 → OMA.R_oeis_a331272_R1.H1 := by
  intro h1 h2 m hm hmod
  rcases Nat.lt_or_ge 750 m with h | h
  · exact h2 m h hmod
  · exact h1 m hm h hmod

end OMA.R_oeis_a331272_R1_H1_R1
