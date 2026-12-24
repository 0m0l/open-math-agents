import OMAReductions.R_oeis_a331272_R1
import Mathlib

/-! Threshold split for H3 of oeis-a331272.R1 at m = 750.
    Proves all 150 cases with 1 ≤ m ≤ 750 and m % 5 = 3. -/

namespace OMA.R_oeis_a331272_R1_H3_R1

open OMA.S_oeis_a331272

private lemma reach_of_iter {a b k : ℕ} (h1 : f^[k] a = b) (h2 : ∃ n : ℕ, T b n = 1) :
    ∃ n : ℕ, T a n = 1 := by
  rcases h2 with ⟨n, hn⟩
  exact ⟨n + k, by unfold T at hn ⊢; rw [Function.iterate_add_apply, h1]; exact hn⟩

private theorem reach_1 : ∃ n : ℕ, T 1 n = 1 := ⟨0, rfl⟩
private theorem reach_3 : ∃ n : ℕ, T 3 n = 1 := reach_of_iter (by decide : f^[5] 3 = 1) reach_1
private theorem reach_8 : ∃ n : ℕ, T 8 n = 1 := reach_of_iter (by decide : f^[5] 8 = 3) reach_3
private theorem reach_100 : ∃ n : ℕ, T 100 n = 1 := reach_of_iter (by decide : f^[5] 100 = 1) reach_1
private theorem reach_13 : ∃ n : ℕ, T 13 n = 1 := reach_of_iter (by decide : f^[3] 13 = 100) reach_100
private theorem reach_27 : ∃ n : ℕ, T 27 n = 1 := reach_of_iter (by decide : f^[5] 27 = 8) reach_8
private theorem reach_18 : ∃ n : ℕ, T 18 n = 1 := reach_of_iter (by decide : f^[4] 18 = 27) reach_27
private theorem reach_250 : ∃ n : ℕ, T 250 n = 1 := reach_of_iter (by decide : f^[5] 250 = 3) reach_3
private theorem reach_28 : ∃ n : ℕ, T 28 n = 1 := reach_of_iter (by decide : f^[5] 28 = 250) reach_250
private theorem reach_23 : ∃ n : ℕ, T 23 n = 1 := reach_of_iter (by decide : f^[2] 23 = 28) reach_28
private theorem reach_33 : ∃ n : ℕ, T 33 n = 1 := reach_of_iter (by decide : f^[3] 33 = 8) reach_8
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
private theorem reach_38 : ∃ n : ℕ, T 38 n = 1 := reach_of_iter (by decide : f^[2] 38 = 46) reach_46
private theorem reach_1400 : ∃ n : ℕ, T 1400 n = 1 := reach_of_iter (by decide : f^[5] 1400 = 410) reach_410
private theorem reach_161 : ∃ n : ℕ, T 161 n = 1 := reach_of_iter (by decide : f^[5] 161 = 1400) reach_1400
private theorem reach_555 : ∃ n : ℕ, T 555 n = 1 := reach_of_iter (by decide : f^[5] 555 = 161) reach_161
private theorem reach_63 : ∃ n : ℕ, T 63 n = 1 := reach_of_iter (by decide : f^[5] 63 = 555) reach_555
private theorem reach_43 : ∃ n : ℕ, T 43 n = 1 := reach_of_iter (by decide : f^[4] 43 = 63) reach_63
private theorem reach_345 : ∃ n : ℕ, T 345 n = 1 := reach_of_iter (by decide : f^[5] 345 = 100) reach_100
private theorem reach_39 : ∃ n : ℕ, T 39 n = 1 := reach_of_iter (by decide : f^[5] 39 = 345) reach_345
private theorem reach_130 : ∃ n : ℕ, T 130 n = 1 := reach_of_iter (by decide : f^[5] 130 = 39) reach_39
private theorem reach_14 : ∃ n : ℕ, T 14 n = 1 := reach_of_iter (by decide : f^[5] 14 = 130) reach_130
private theorem reach_48 : ∃ n : ℕ, T 48 n = 1 := reach_of_iter (by decide : f^[5] 48 = 14) reach_14
private theorem reach_93 : ∃ n : ℕ, T 93 n = 1 := reach_of_iter (by decide : f^[5] 93 = 27) reach_27
private theorem reach_320 : ∃ n : ℕ, T 320 n = 1 := reach_of_iter (by decide : f^[5] 320 = 93) reach_93
private theorem reach_53 : ∃ n : ℕ, T 53 n = 1 := reach_of_iter (by decide : f^[1] 53 = 320) reach_320
private theorem reach_58 : ∃ n : ℕ, T 58 n = 1 := reach_of_iter (by decide : f^[3] 58 = 14) reach_14
private theorem reach_68 : ∃ n : ℕ, T 68 n = 1 := reach_of_iter (by decide : f^[1] 68 = 410) reach_410
private theorem reach_45 : ∃ n : ℕ, T 45 n = 1 := reach_of_iter (by decide : f^[5] 45 = 14) reach_14
private theorem reach_154 : ∃ n : ℕ, T 154 n = 1 := reach_of_iter (by decide : f^[5] 154 = 45) reach_45
private theorem reach_530 : ∃ n : ℕ, T 530 n = 1 := reach_of_iter (by decide : f^[5] 530 = 154) reach_154
private theorem reach_73 : ∃ n : ℕ, T 73 n = 1 := reach_of_iter (by decide : f^[3] 73 = 530) reach_530
private theorem reach_1185 : ∃ n : ℕ, T 1185 n = 1 := reach_of_iter (by decide : f^[5] 1185 = 345) reach_345
private theorem reach_136 : ∃ n : ℕ, T 136 n = 1 := reach_of_iter (by decide : f^[5] 136 = 1185) reach_1185
private theorem reach_470 : ∃ n : ℕ, T 470 n = 1 := reach_of_iter (by decide : f^[5] 470 = 136) reach_136
private theorem reach_78 : ∃ n : ℕ, T 78 n = 1 := reach_of_iter (by decide : f^[1] 78 = 470) reach_470
private theorem reach_83 : ∃ n : ℕ, T 83 n = 1 := reach_of_iter (by decide : f^[2] 83 = 100) reach_100
private theorem reach_88 : ∃ n : ℕ, T 88 n = 1 := reach_of_iter (by decide : f^[1] 88 = 530) reach_530
private theorem reach_1240 : ∃ n : ℕ, T 1240 n = 1 := reach_of_iter (by decide : f^[5] 1240 = 358) reach_358
private theorem reach_142 : ∃ n : ℕ, T 142 n = 1 := reach_of_iter (by decide : f^[5] 142 = 1240) reach_1240
private theorem reach_98 : ∃ n : ℕ, T 98 n = 1 := reach_of_iter (by decide : f^[4] 98 = 142) reach_142
private theorem reach_149 : ∃ n : ℕ, T 149 n = 1 := reach_of_iter (by decide : f^[5] 149 = 43) reach_43
private theorem reach_103 : ∃ n : ℕ, T 103 n = 1 := reach_of_iter (by decide : f^[4] 103 = 149) reach_149
private theorem reach_108 : ∃ n : ℕ, T 108 n = 1 := reach_of_iter (by decide : f^[2] 108 = 130) reach_130
private theorem reach_113 : ∃ n : ℕ, T 113 n = 1 := reach_of_iter (by decide : f^[2] 113 = 136) reach_136
private theorem reach_118 : ∃ n : ℕ, T 118 n = 1 := reach_of_iter (by decide : f^[2] 118 = 142) reach_142
private theorem reach_536 : ∃ n : ℕ, T 536 n = 1 := reach_of_iter (by decide : f^[5] 536 = 4640) reach_4640
private theorem reach_1855 : ∃ n : ℕ, T 1855 n = 1 := reach_of_iter (by decide : f^[5] 1855 = 536) reach_536
private theorem reach_214 : ∃ n : ℕ, T 214 n = 1 := reach_of_iter (by decide : f^[5] 214 = 1855) reach_1855
private theorem reach_740 : ∃ n : ℕ, T 740 n = 1 := reach_of_iter (by decide : f^[5] 740 = 214) reach_214
private theorem reach_123 : ∃ n : ℕ, T 123 n = 1 := reach_of_iter (by decide : f^[1] 123 = 740) reach_740
private theorem reach_128 : ∃ n : ℕ, T 128 n = 1 := reach_of_iter (by decide : f^[2] 128 = 154) reach_154
private theorem reach_133 : ∃ n : ℕ, T 133 n = 1 := reach_of_iter (by decide : f^[5] 133 = 39) reach_39
private theorem reach_830 : ∃ n : ℕ, T 830 n = 1 := reach_of_iter (by decide : f^[5] 830 = 8) reach_8
private theorem reach_138 : ∃ n : ℕ, T 138 n = 1 := reach_of_iter (by decide : f^[1] 138 = 830) reach_830
private theorem reach_143 : ∃ n : ℕ, T 143 n = 1 := reach_of_iter (by decide : f^[3] 143 = 1035) reach_1035
private theorem reach_148 : ∃ n : ℕ, T 148 n = 1 := reach_of_iter (by decide : f^[4] 148 = 214) reach_214
private theorem reach_1105 : ∃ n : ℕ, T 1105 n = 1 := reach_of_iter (by decide : f^[5] 1105 = 320) reach_320
private theorem reach_153 : ∃ n : ℕ, T 153 n = 1 := reach_of_iter (by decide : f^[3] 153 = 1105) reach_1105
private theorem reach_158 : ∃ n : ℕ, T 158 n = 1 := reach_of_iter (by decide : f^[3] 158 = 38) reach_38
private theorem reach_1420 : ∃ n : ℕ, T 1420 n = 1 := reach_of_iter (by decide : f^[5] 1420 = 410) reach_410
private theorem reach_163 : ∃ n : ℕ, T 163 n = 1 := reach_of_iter (by decide : f^[5] 163 = 1420) reach_1420
private theorem reach_253 : ∃ n : ℕ, T 253 n = 1 := reach_of_iter (by decide : f^[5] 253 = 73) reach_73
private theorem reach_878 : ∃ n : ℕ, T 878 n = 1 := reach_of_iter (by decide : f^[5] 878 = 253) reach_253
private theorem reach_3045 : ∃ n : ℕ, T 3045 n = 1 := reach_of_iter (by decide : f^[5] 3045 = 878) reach_878
private theorem reach_351 : ∃ n : ℕ, T 351 n = 1 := reach_of_iter (by decide : f^[5] 351 = 3045) reach_3045
private theorem reach_1215 : ∃ n : ℕ, T 1215 n = 1 := reach_of_iter (by decide : f^[5] 1215 = 351) reach_351
private theorem reach_168 : ∃ n : ℕ, T 168 n = 1 := reach_of_iter (by decide : f^[3] 168 = 1215) reach_1215
private theorem reach_173 : ∃ n : ℕ, T 173 n = 1 := reach_of_iter (by decide : f^[4] 173 = 250) reach_250
private theorem reach_178 : ∃ n : ℕ, T 178 n = 1 := reach_of_iter (by decide : f^[2] 178 = 214) reach_214
private theorem reach_183 : ∃ n : ℕ, T 183 n = 1 := reach_of_iter (by decide : f^[5] 183 = 53) reach_53
private theorem reach_7075 : ∃ n : ℕ, T 7075 n = 1 := reach_of_iter (by decide : f^[5] 7075 = 68) reach_68
private theorem reach_818 : ∃ n : ℕ, T 818 n = 1 := reach_of_iter (by decide : f^[5] 818 = 7075) reach_7075
private theorem reach_2835 : ∃ n : ℕ, T 2835 n = 1 := reach_of_iter (by decide : f^[5] 2835 = 818) reach_818
private theorem reach_327 : ∃ n : ℕ, T 327 n = 1 := reach_of_iter (by decide : f^[5] 327 = 2835) reach_2835
private theorem reach_1130 : ∃ n : ℕ, T 1130 n = 1 := reach_of_iter (by decide : f^[5] 1130 = 327) reach_327
private theorem reach_188 : ∃ n : ℕ, T 188 n = 1 := reach_of_iter (by decide : f^[1] 188 = 1130) reach_1130
private theorem reach_335 : ∃ n : ℕ, T 335 n = 1 := reach_of_iter (by decide : f^[5] 335 = 98) reach_98
private theorem reach_1160 : ∃ n : ℕ, T 1160 n = 1 := reach_of_iter (by decide : f^[5] 1160 = 335) reach_335
private theorem reach_193 : ∃ n : ℕ, T 193 n = 1 := reach_of_iter (by decide : f^[1] 193 = 1160) reach_1160
private theorem reach_3580 : ∃ n : ℕ, T 3580 n = 1 := reach_of_iter (by decide : f^[5] 3580 = 1035) reach_1035
private theorem reach_413 : ∃ n : ℕ, T 413 n = 1 := reach_of_iter (by decide : f^[5] 413 = 3580) reach_3580
private theorem reach_1430 : ∃ n : ℕ, T 1430 n = 1 := reach_of_iter (by decide : f^[5] 1430 = 413) reach_413
private theorem reach_198 : ∃ n : ℕ, T 198 n = 1 := reach_of_iter (by decide : f^[3] 198 = 1430) reach_1430
private theorem reach_129 : ∃ n : ℕ, T 129 n = 1 := reach_of_iter (by decide : f^[5] 129 = 38) reach_38
private theorem reach_445 : ∃ n : ℕ, T 445 n = 1 := reach_of_iter (by decide : f^[5] 445 = 129) reach_129
private theorem reach_1540 : ∃ n : ℕ, T 1540 n = 1 := reach_of_iter (by decide : f^[5] 1540 = 445) reach_445
private theorem reach_177 : ∃ n : ℕ, T 177 n = 1 := reach_of_iter (by decide : f^[5] 177 = 1540) reach_1540
private theorem reach_610 : ∃ n : ℕ, T 610 n = 1 := reach_of_iter (by decide : f^[5] 610 = 177) reach_177
private theorem reach_2115 : ∃ n : ℕ, T 2115 n = 1 := reach_of_iter (by decide : f^[5] 2115 = 610) reach_610
private theorem reach_244 : ∃ n : ℕ, T 244 n = 1 := reach_of_iter (by decide : f^[5] 244 = 2115) reach_2115
private theorem reach_203 : ∃ n : ℕ, T 203 n = 1 := reach_of_iter (by decide : f^[2] 203 = 244) reach_244
private theorem reach_208 : ∃ n : ℕ, T 208 n = 1 := reach_of_iter (by decide : f^[2] 208 = 250) reach_250
private theorem reach_213 : ∃ n : ℕ, T 213 n = 1 := reach_of_iter (by decide : f^[3] 213 = 1540) reach_1540
private theorem reach_218 : ∃ n : ℕ, T 218 n = 1 := reach_of_iter (by decide : f^[5] 218 = 63) reach_63
private theorem reach_322 : ∃ n : ℕ, T 322 n = 1 := reach_of_iter (by decide : f^[5] 322 = 93) reach_93
private theorem reach_223 : ∃ n : ℕ, T 223 n = 1 := reach_of_iter (by decide : f^[4] 223 = 322) reach_322
private theorem reach_79 : ∃ n : ℕ, T 79 n = 1 := reach_of_iter (by decide : f^[5] 79 = 23) reach_23
private theorem reach_274 : ∃ n : ℕ, T 274 n = 1 := reach_of_iter (by decide : f^[5] 274 = 79) reach_79
private theorem reach_228 : ∃ n : ℕ, T 228 n = 1 := reach_of_iter (by decide : f^[2] 228 = 274) reach_274
private theorem reach_233 : ∃ n : ℕ, T 233 n = 1 := reach_of_iter (by decide : f^[1] 233 = 1400) reach_1400
private theorem reach_238 : ∃ n : ℕ, T 238 n = 1 := reach_of_iter (by decide : f^[1] 238 = 1430) reach_1430
private theorem reach_243 : ∃ n : ℕ, T 243 n = 1 := reach_of_iter (by decide : f^[4] 243 = 351) reach_351
private theorem reach_248 : ∃ n : ℕ, T 248 n = 1 := reach_of_iter (by decide : f^[4] 248 = 358) reach_358
private theorem reach_310 : ∃ n : ℕ, T 310 n = 1 := reach_of_iter (by decide : f^[5] 310 = 3) reach_3
private theorem reach_258 : ∃ n : ℕ, T 258 n = 1 := reach_of_iter (by decide : f^[2] 258 = 310) reach_310
private theorem reach_1900 : ∃ n : ℕ, T 1900 n = 1 := reach_of_iter (by decide : f^[5] 1900 = 555) reach_555
private theorem reach_263 : ∃ n : ℕ, T 263 n = 1 := reach_of_iter (by decide : f^[3] 263 = 1900) reach_1900
private theorem reach_268 : ∃ n : ℕ, T 268 n = 1 := reach_of_iter (by decide : f^[2] 268 = 322) reach_322
private theorem reach_4915 : ∃ n : ℕ, T 4915 n = 1 := reach_of_iter (by decide : f^[5] 4915 = 1420) reach_1420
private theorem reach_568 : ∃ n : ℕ, T 568 n = 1 := reach_of_iter (by decide : f^[5] 568 = 4915) reach_4915
private theorem reach_1970 : ∃ n : ℕ, T 1970 n = 1 := reach_of_iter (by decide : f^[5] 1970 = 568) reach_568
private theorem reach_273 : ∃ n : ℕ, T 273 n = 1 := reach_of_iter (by decide : f^[3] 273 = 1970) reach_1970
private theorem reach_1455 : ∃ n : ℕ, T 1455 n = 1 := reach_of_iter (by decide : f^[5] 1455 = 14) reach_14
private theorem reach_167 : ∃ n : ℕ, T 167 n = 1 := reach_of_iter (by decide : f^[5] 167 = 1455) reach_1455
private theorem reach_579 : ∃ n : ℕ, T 579 n = 1 := reach_of_iter (by decide : f^[5] 579 = 167) reach_167
private theorem reach_2005 : ∃ n : ℕ, T 2005 n = 1 := reach_of_iter (by decide : f^[5] 2005 = 579) reach_579
private theorem reach_278 : ∃ n : ℕ, T 278 n = 1 := reach_of_iter (by decide : f^[3] 278 = 2005) reach_2005
private theorem reach_283 : ∃ n : ℕ, T 283 n = 1 := reach_of_iter (by decide : f^[3] 283 = 68) reach_68
private theorem reach_346 : ∃ n : ℕ, T 346 n = 1 := reach_of_iter (by decide : f^[5] 346 = 100) reach_100
private theorem reach_288 : ∃ n : ℕ, T 288 n = 1 := reach_of_iter (by decide : f^[2] 288 = 346) reach_346
private theorem reach_293 : ∃ n : ℕ, T 293 n = 1 := reach_of_iter (by decide : f^[3] 293 = 2115) reach_2115
private theorem reach_298 : ∃ n : ℕ, T 298 n = 1 := reach_of_iter (by decide : f^[2] 298 = 358) reach_358
private theorem reach_437 : ∃ n : ℕ, T 437 n = 1 := reach_of_iter (by decide : f^[5] 437 = 130) reach_130
private theorem reach_303 : ∃ n : ℕ, T 303 n = 1 := reach_of_iter (by decide : f^[4] 303 = 437) reach_437
private theorem reach_308 : ∃ n : ℕ, T 308 n = 1 := reach_of_iter (by decide : f^[4] 308 = 445) reach_445
private theorem reach_652 : ∃ n : ℕ, T 652 n = 1 := reach_of_iter (by decide : f^[5] 652 = 188) reach_188
private theorem reach_2260 : ∃ n : ℕ, T 2260 n = 1 := reach_of_iter (by decide : f^[5] 2260 = 652) reach_652
private theorem reach_313 : ∃ n : ℕ, T 313 n = 1 := reach_of_iter (by decide : f^[3] 313 = 2260) reach_2260
private theorem reach_159 : ∃ n : ℕ, T 159 n = 1 := reach_of_iter (by decide : f^[5] 159 = 46) reach_46
private theorem reach_551 : ∃ n : ℕ, T 551 n = 1 := reach_of_iter (by decide : f^[5] 551 = 159) reach_159
private theorem reach_1910 : ∃ n : ℕ, T 1910 n = 1 := reach_of_iter (by decide : f^[5] 1910 = 551) reach_551
private theorem reach_318 : ∃ n : ℕ, T 318 n = 1 := reach_of_iter (by decide : f^[1] 318 = 1910) reach_1910
private theorem reach_2800 : ∃ n : ℕ, T 2800 n = 1 := reach_of_iter (by decide : f^[5] 2800 = 27) reach_27
private theorem reach_323 : ∃ n : ℕ, T 323 n = 1 := reach_of_iter (by decide : f^[5] 323 = 2800) reach_2800
private theorem reach_328 : ∃ n : ℕ, T 328 n = 1 := reach_of_iter (by decide : f^[1] 328 = 1970) reach_1970
private theorem reach_333 : ∃ n : ℕ, T 333 n = 1 := reach_of_iter (by decide : f^[5] 333 = 100) reach_100
private theorem reach_704 : ∃ n : ℕ, T 704 n = 1 := reach_of_iter (by decide : f^[5] 704 = 203) reach_203
private theorem reach_2440 : ∃ n : ℕ, T 2440 n = 1 := reach_of_iter (by decide : f^[5] 2440 = 704) reach_704
private theorem reach_338 : ∃ n : ℕ, T 338 n = 1 := reach_of_iter (by decide : f^[3] 338 = 2440) reach_2440
private theorem reach_412 : ∃ n : ℕ, T 412 n = 1 := reach_of_iter (by decide : f^[5] 412 = 119) reach_119
private theorem reach_343 : ∃ n : ℕ, T 343 n = 1 := reach_of_iter (by decide : f^[2] 343 = 412) reach_412
private theorem reach_10825 : ∃ n : ℕ, T 10825 n = 1 := reach_of_iter (by decide : f^[5] 10825 = 104) reach_104
private theorem reach_1252 : ∃ n : ℕ, T 1252 n = 1 := reach_of_iter (by decide : f^[5] 1252 = 10825) reach_10825
private theorem reach_4345 : ∃ n : ℕ, T 4345 n = 1 := reach_of_iter (by decide : f^[5] 4345 = 1252) reach_1252
private theorem reach_502 : ∃ n : ℕ, T 502 n = 1 := reach_of_iter (by decide : f^[5] 502 = 4345) reach_4345
private theorem reach_348 : ∃ n : ℕ, T 348 n = 1 := reach_of_iter (by decide : f^[4] 348 = 502) reach_502
private theorem reach_1525 : ∃ n : ℕ, T 1525 n = 1 := reach_of_iter (by decide : f^[5] 1525 = 445) reach_445
private theorem reach_5290 : ∃ n : ℕ, T 5290 n = 1 := reach_of_iter (by decide : f^[5] 5290 = 1525) reach_1525
private theorem reach_611 : ∃ n : ℕ, T 611 n = 1 := reach_of_iter (by decide : f^[5] 611 = 5290) reach_5290
private theorem reach_2120 : ∃ n : ℕ, T 2120 n = 1 := reach_of_iter (by decide : f^[5] 2120 = 611) reach_611
private theorem reach_353 : ∃ n : ℕ, T 353 n = 1 := reach_of_iter (by decide : f^[1] 353 = 2120) reach_2120
private theorem reach_910 : ∃ n : ℕ, T 910 n = 1 := reach_of_iter (by decide : f^[5] 910 = 263) reach_263
private theorem reach_3145 : ∃ n : ℕ, T 3145 n = 1 := reach_of_iter (by decide : f^[5] 3145 = 910) reach_910
private theorem reach_363 : ∃ n : ℕ, T 363 n = 1 := reach_of_iter (by decide : f^[5] 363 = 3145) reach_3145
private theorem reach_3830 : ∃ n : ℕ, T 3830 n = 1 := reach_of_iter (by decide : f^[5] 3830 = 1105) reach_1105
private theorem reach_442 : ∃ n : ℕ, T 442 n = 1 := reach_of_iter (by decide : f^[5] 442 = 3830) reach_3830
private theorem reach_368 : ∃ n : ℕ, T 368 n = 1 := reach_of_iter (by decide : f^[2] 368 = 442) reach_442
private theorem reach_9675 : ∃ n : ℕ, T 9675 n = 1 := reach_of_iter (by decide : f^[5] 9675 = 93) reach_93
private theorem reach_1119 : ∃ n : ℕ, T 1119 n = 1 := reach_of_iter (by decide : f^[5] 1119 = 9675) reach_9675
private theorem reach_3880 : ∃ n : ℕ, T 3880 n = 1 := reach_of_iter (by decide : f^[5] 3880 = 1119) reach_1119
private theorem reach_448 : ∃ n : ℕ, T 448 n = 1 := reach_of_iter (by decide : f^[5] 448 = 3880) reach_3880
private theorem reach_373 : ∃ n : ℕ, T 373 n = 1 := reach_of_iter (by decide : f^[2] 373 = 448) reach_448
private theorem reach_545 : ∃ n : ℕ, T 545 n = 1 := reach_of_iter (by decide : f^[5] 545 = 158) reach_158
private theorem reach_378 : ∃ n : ℕ, T 378 n = 1 := reach_of_iter (by decide : f^[4] 378 = 545) reach_545
private theorem reach_383 : ∃ n : ℕ, T 383 n = 1 := reach_of_iter (by decide : f^[4] 383 = 555) reach_555
private theorem reach_388 : ∃ n : ℕ, T 388 n = 1 := reach_of_iter (by decide : f^[3] 388 = 2800) reach_2800
private theorem reach_393 : ∃ n : ℕ, T 393 n = 1 := reach_of_iter (by decide : f^[3] 393 = 2835) reach_2835
private theorem reach_12375 : ∃ n : ℕ, T 12375 n = 1 := reach_of_iter (by decide : f^[5] 12375 = 119) reach_119
private theorem reach_1431 : ∃ n : ℕ, T 1431 n = 1 := reach_of_iter (by decide : f^[5] 1431 = 12375) reach_12375
private theorem reach_4965 : ∃ n : ℕ, T 4965 n = 1 := reach_of_iter (by decide : f^[5] 4965 = 1431) reach_1431
private theorem reach_574 : ∃ n : ℕ, T 574 n = 1 := reach_of_iter (by decide : f^[5] 574 = 4965) reach_4965
private theorem reach_398 : ∃ n : ℕ, T 398 n = 1 := reach_of_iter (by decide : f^[4] 398 = 574) reach_574
private theorem reach_6040 : ∃ n : ℕ, T 6040 n = 1 := reach_of_iter (by decide : f^[5] 6040 = 58) reach_58
private theorem reach_698 : ∃ n : ℕ, T 698 n = 1 := reach_of_iter (by decide : f^[5] 698 = 6040) reach_6040
private theorem reach_2420 : ∃ n : ℕ, T 2420 n = 1 := reach_of_iter (by decide : f^[5] 2420 = 698) reach_698
private theorem reach_403 : ∃ n : ℕ, T 403 n = 1 := reach_of_iter (by decide : f^[1] 403 = 2420) reach_2420
private theorem reach_408 : ∃ n : ℕ, T 408 n = 1 := reach_of_iter (by decide : f^[3] 408 = 98) reach_98
private theorem reach_418 : ∃ n : ℕ, T 418 n = 1 := reach_of_iter (by decide : f^[2] 418 = 502) reach_502
private theorem reach_423 : ∃ n : ℕ, T 423 n = 1 := reach_of_iter (by decide : f^[4] 423 = 610) reach_610
private theorem reach_617 : ∃ n : ℕ, T 617 n = 1 := reach_of_iter (by decide : f^[5] 617 = 178) reach_178
private theorem reach_428 : ∃ n : ℕ, T 428 n = 1 := reach_of_iter (by decide : f^[4] 428 = 617) reach_617
private theorem reach_433 : ∃ n : ℕ, T 433 n = 1 := reach_of_iter (by decide : f^[3] 433 = 104) reach_104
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
private theorem reach_2630 : ∃ n : ℕ, T 2630 n = 1 := reach_of_iter (by decide : f^[5] 2630 = 759) reach_759
private theorem reach_438 : ∃ n : ℕ, T 438 n = 1 := reach_of_iter (by decide : f^[1] 438 = 2630) reach_2630
private theorem reach_7330 : ∃ n : ℕ, T 7330 n = 1 := reach_of_iter (by decide : f^[5] 7330 = 2115) reach_2115
private theorem reach_25435 : ∃ n : ℕ, T 25435 n = 1 := reach_of_iter (by decide : f^[5] 25435 = 7330) reach_7330
private theorem reach_2943 : ∃ n : ℕ, T 2943 n = 1 := reach_of_iter (by decide : f^[5] 2943 = 25435) reach_25435
private theorem reach_10215 : ∃ n : ℕ, T 10215 n = 1 := reach_of_iter (by decide : f^[5] 10215 = 2943) reach_2943
private theorem reach_35455 : ∃ n : ℕ, T 35455 n = 1 := reach_of_iter (by decide : f^[5] 35455 = 10215) reach_10215
private theorem reach_4103 : ∃ n : ℕ, T 4103 n = 1 := reach_of_iter (by decide : f^[5] 4103 = 35455) reach_35455
private theorem reach_14245 : ∃ n : ℕ, T 14245 n = 1 := reach_of_iter (by decide : f^[5] 14245 = 4103) reach_4103
private theorem reach_1648 : ∃ n : ℕ, T 1648 n = 1 := reach_of_iter (by decide : f^[5] 1648 = 14245) reach_14245
private theorem reach_5720 : ∃ n : ℕ, T 5720 n = 1 := reach_of_iter (by decide : f^[5] 5720 = 1648) reach_1648
private theorem reach_19850 : ∃ n : ℕ, T 19850 n = 1 := reach_of_iter (by decide : f^[5] 19850 = 5720) reach_5720
private theorem reach_2296 : ∃ n : ℕ, T 2296 n = 1 := reach_of_iter (by decide : f^[5] 2296 = 19850) reach_19850
private theorem reach_7970 : ∃ n : ℕ, T 7970 n = 1 := reach_of_iter (by decide : f^[5] 7970 = 2296) reach_2296
private theorem reach_921 : ∃ n : ℕ, T 921 n = 1 := reach_of_iter (by decide : f^[5] 921 = 7970) reach_7970
private theorem reach_3195 : ∃ n : ℕ, T 3195 n = 1 := reach_of_iter (by decide : f^[5] 3195 = 921) reach_921
private theorem reach_443 : ∃ n : ℕ, T 443 n = 1 := reach_of_iter (by decide : f^[3] 443 = 3195) reach_3195
private theorem reach_3920 : ∃ n : ℕ, T 3920 n = 1 := reach_of_iter (by decide : f^[5] 3920 = 1130) reach_1130
private theorem reach_453 : ∃ n : ℕ, T 453 n = 1 := reach_of_iter (by decide : f^[5] 453 = 3920) reach_3920
private theorem reach_2750 : ∃ n : ℕ, T 2750 n = 1 := reach_of_iter (by decide : f^[5] 2750 = 27) reach_27
private theorem reach_458 : ∃ n : ℕ, T 458 n = 1 := reach_of_iter (by decide : f^[1] 458 = 2750) reach_2750
private theorem reach_10000 : ∃ n : ℕ, T 10000 n = 1 := reach_of_iter (by decide : f^[5] 10000 = 100) reach_100
private theorem reach_1156 : ∃ n : ℕ, T 1156 n = 1 := reach_of_iter (by decide : f^[5] 1156 = 10000) reach_10000
private theorem reach_4010 : ∃ n : ℕ, T 4010 n = 1 := reach_of_iter (by decide : f^[5] 4010 = 1156) reach_1156
private theorem reach_463 : ∃ n : ℕ, T 463 n = 1 := reach_of_iter (by decide : f^[5] 463 = 4010) reach_4010
private theorem reach_2810 : ∃ n : ℕ, T 2810 n = 1 := reach_of_iter (by decide : f^[5] 2810 = 27) reach_27
private theorem reach_468 : ∃ n : ℕ, T 468 n = 1 := reach_of_iter (by decide : f^[1] 468 = 2810) reach_2810
private theorem reach_473 : ∃ n : ℕ, T 473 n = 1 := reach_of_iter (by decide : f^[2] 473 = 568) reach_568
private theorem reach_478 : ∃ n : ℕ, T 478 n = 1 := reach_of_iter (by decide : f^[2] 478 = 574) reach_574
private theorem reach_2900 : ∃ n : ℕ, T 2900 n = 1 := reach_of_iter (by decide : f^[5] 2900 = 28) reach_28
private theorem reach_483 : ∃ n : ℕ, T 483 n = 1 := reach_of_iter (by decide : f^[1] 483 = 2900) reach_2900
private theorem reach_488 : ∃ n : ℕ, T 488 n = 1 := reach_of_iter (by decide : f^[4] 488 = 704) reach_704
private theorem reach_854 : ∃ n : ℕ, T 854 n = 1 := reach_of_iter (by decide : f^[5] 854 = 250) reach_250
private theorem reach_2960 : ∃ n : ℕ, T 2960 n = 1 := reach_of_iter (by decide : f^[5] 2960 = 854) reach_854
private theorem reach_493 : ∃ n : ℕ, T 493 n = 1 := reach_of_iter (by decide : f^[1] 493 = 2960) reach_2960
private theorem reach_3590 : ∃ n : ℕ, T 3590 n = 1 := reach_of_iter (by decide : f^[5] 3590 = 1035) reach_1035
private theorem reach_498 : ∃ n : ℕ, T 498 n = 1 := reach_of_iter (by decide : f^[3] 498 = 3590) reach_3590
private theorem reach_145 : ∃ n : ℕ, T 145 n = 1 := reach_of_iter (by decide : f^[5] 145 = 45) reach_45
private theorem reach_503 : ∃ n : ℕ, T 503 n = 1 := reach_of_iter (by decide : f^[5] 503 = 145) reach_145
private theorem reach_508 : ∃ n : ℕ, T 508 n = 1 := reach_of_iter (by decide : f^[2] 508 = 610) reach_610
private theorem reach_513 : ∃ n : ℕ, T 513 n = 1 := reach_of_iter (by decide : f^[4] 513 = 740) reach_740
private theorem reach_518 : ∃ n : ℕ, T 518 n = 1 := reach_of_iter (by decide : f^[4] 518 = 747) reach_747
private theorem reach_754 : ∃ n : ℕ, T 754 n = 1 := reach_of_iter (by decide : f^[5] 754 = 218) reach_218
private theorem reach_523 : ∃ n : ℕ, T 523 n = 1 := reach_of_iter (by decide : f^[4] 523 = 754) reach_754
private theorem reach_1255 : ∃ n : ℕ, T 1255 n = 1 := reach_of_iter (by decide : f^[5] 1255 = 363) reach_363
private theorem reach_4354 : ∃ n : ℕ, T 4354 n = 1 := reach_of_iter (by decide : f^[5] 4354 = 1255) reach_1255
private theorem reach_15115 : ∃ n : ℕ, T 15115 n = 1 := reach_of_iter (by decide : f^[5] 15115 = 4354) reach_4354
private theorem reach_1749 : ∃ n : ℕ, T 1749 n = 1 := reach_of_iter (by decide : f^[5] 1749 = 15115) reach_15115
private theorem reach_6070 : ∃ n : ℕ, T 6070 n = 1 := reach_of_iter (by decide : f^[5] 6070 = 1749) reach_1749
private theorem reach_701 : ∃ n : ℕ, T 701 n = 1 := reach_of_iter (by decide : f^[5] 701 = 6070) reach_6070
private theorem reach_2433 : ∃ n : ℕ, T 2433 n = 1 := reach_of_iter (by decide : f^[5] 2433 = 701) reach_701
private theorem reach_8445 : ∃ n : ℕ, T 8445 n = 1 := reach_of_iter (by decide : f^[5] 8445 = 2433) reach_2433
private theorem reach_976 : ∃ n : ℕ, T 976 n = 1 := reach_of_iter (by decide : f^[5] 976 = 8445) reach_8445
private theorem reach_101650 : ∃ n : ℕ, T 101650 n = 1 := reach_of_iter (by decide : f^[5] 101650 = 976) reach_976
private theorem reach_11764 : ∃ n : ℕ, T 11764 n = 1 := reach_of_iter (by decide : f^[5] 11764 = 101650) reach_101650
private theorem reach_40845 : ∃ n : ℕ, T 40845 n = 1 := reach_of_iter (by decide : f^[5] 40845 = 11764) reach_11764
private theorem reach_4726 : ∃ n : ℕ, T 4726 n = 1 := reach_of_iter (by decide : f^[5] 4726 = 40845) reach_40845
private theorem reach_16405 : ∃ n : ℕ, T 16405 n = 1 := reach_of_iter (by decide : f^[5] 16405 = 4726) reach_4726
private theorem reach_1898 : ∃ n : ℕ, T 1898 n = 1 := reach_of_iter (by decide : f^[5] 1898 = 16405) reach_16405
private theorem reach_6585 : ∃ n : ℕ, T 6585 n = 1 := reach_of_iter (by decide : f^[5] 6585 = 1898) reach_1898
private theorem reach_761 : ∃ n : ℕ, T 761 n = 1 := reach_of_iter (by decide : f^[5] 761 = 6585) reach_6585
private theorem reach_528 : ∃ n : ℕ, T 528 n = 1 := reach_of_iter (by decide : f^[4] 528 = 761) reach_761
private theorem reach_533 : ∃ n : ℕ, T 533 n = 1 := reach_of_iter (by decide : f^[3] 533 = 128) reach_128
private theorem reach_538 : ∃ n : ℕ, T 538 n = 1 := reach_of_iter (by decide : f^[3] 538 = 3880) reach_3880
private theorem reach_543 : ∃ n : ℕ, T 543 n = 1 := reach_of_iter (by decide : f^[2] 543 = 652) reach_652
private theorem reach_548 : ∃ n : ℕ, T 548 n = 1 := reach_of_iter (by decide : f^[5] 548 = 158) reach_158
private theorem reach_1379 : ∃ n : ℕ, T 1379 n = 1 := reach_of_iter (by decide : f^[5] 1379 = 398) reach_398
private theorem reach_4785 : ∃ n : ℕ, T 4785 n = 1 := reach_of_iter (by decide : f^[5] 4785 = 1379) reach_1379
private theorem reach_553 : ∃ n : ℕ, T 553 n = 1 := reach_of_iter (by decide : f^[5] 553 = 4785) reach_4785
private theorem reach_558 : ∃ n : ℕ, T 558 n = 1 := reach_of_iter (by decide : f^[5] 558 = 161) reach_161
private theorem reach_4060 : ∃ n : ℕ, T 4060 n = 1 := reach_of_iter (by decide : f^[5] 4060 = 39) reach_39
private theorem reach_563 : ∃ n : ℕ, T 563 n = 1 := reach_of_iter (by decide : f^[3] 563 = 4060) reach_4060
private theorem reach_4960 : ∃ n : ℕ, T 4960 n = 1 := reach_of_iter (by decide : f^[5] 4960 = 1430) reach_1430
private theorem reach_573 : ∃ n : ℕ, T 573 n = 1 := reach_of_iter (by decide : f^[5] 573 = 4960) reach_4960
private theorem reach_833 : ∃ n : ℕ, T 833 n = 1 := reach_of_iter (by decide : f^[5] 833 = 8) reach_8
private theorem reach_578 : ∃ n : ℕ, T 578 n = 1 := reach_of_iter (by decide : f^[4] 578 = 833) reach_833
private theorem reach_583 : ∃ n : ℕ, T 583 n = 1 := reach_of_iter (by decide : f^[4] 583 = 28) reach_28
private theorem reach_10570 : ∃ n : ℕ, T 10570 n = 1 := reach_of_iter (by decide : f^[5] 10570 = 3045) reach_3045
private theorem reach_1222 : ∃ n : ℕ, T 1222 n = 1 := reach_of_iter (by decide : f^[5] 1222 = 10570) reach_10570
private theorem reach_4240 : ∃ n : ℕ, T 4240 n = 1 := reach_of_iter (by decide : f^[5] 4240 = 1222) reach_1222
private theorem reach_588 : ∃ n : ℕ, T 588 n = 1 := reach_of_iter (by decide : f^[3] 588 = 4240) reach_4240
private theorem reach_4275 : ∃ n : ℕ, T 4275 n = 1 := reach_of_iter (by decide : f^[5] 4275 = 1240) reach_1240
private theorem reach_593 : ∃ n : ℕ, T 593 n = 1 := reach_of_iter (by decide : f^[3] 593 = 4275) reach_4275
private theorem reach_598 : ∃ n : ℕ, T 598 n = 1 := reach_of_iter (by decide : f^[1] 598 = 3590) reach_3590
private theorem reach_603 : ∃ n : ℕ, T 603 n = 1 := reach_of_iter (by decide : f^[3] 603 = 4345) reach_4345
private theorem reach_1060 : ∃ n : ℕ, T 1060 n = 1 := reach_of_iter (by decide : f^[5] 1060 = 310) reach_310
private theorem reach_3650 : ∃ n : ℕ, T 3650 n = 1 := reach_of_iter (by decide : f^[5] 3650 = 1060) reach_1060
private theorem reach_608 : ∃ n : ℕ, T 608 n = 1 := reach_of_iter (by decide : f^[1] 608 = 3650) reach_3650
private theorem reach_1835 : ∃ n : ℕ, T 1835 n = 1 := reach_of_iter (by decide : f^[5] 1835 = 530) reach_530
private theorem reach_6370 : ∃ n : ℕ, T 6370 n = 1 := reach_of_iter (by decide : f^[5] 6370 = 1835) reach_1835
private theorem reach_736 : ∃ n : ℕ, T 736 n = 1 := reach_of_iter (by decide : f^[5] 736 = 6370) reach_6370
private theorem reach_613 : ∃ n : ℕ, T 613 n = 1 := reach_of_iter (by decide : f^[2] 613 = 736) reach_736
private theorem reach_742 : ∃ n : ℕ, T 742 n = 1 := reach_of_iter (by decide : f^[5] 742 = 214) reach_214
private theorem reach_618 : ∃ n : ℕ, T 618 n = 1 := reach_of_iter (by decide : f^[2] 618 = 742) reach_742
private theorem reach_13425 : ∃ n : ℕ, T 13425 n = 1 := reach_of_iter (by decide : f^[5] 13425 = 129) reach_129
private theorem reach_1553 : ∃ n : ℕ, T 1553 n = 1 := reach_of_iter (by decide : f^[5] 1553 = 13425) reach_13425
private theorem reach_5390 : ∃ n : ℕ, T 5390 n = 1 := reach_of_iter (by decide : f^[5] 5390 = 1553) reach_1553
private theorem reach_623 : ∃ n : ℕ, T 623 n = 1 := reach_of_iter (by decide : f^[5] 623 = 5390) reach_5390
private theorem reach_628 : ∃ n : ℕ, T 628 n = 1 := reach_of_iter (by decide : f^[2] 628 = 754) reach_754
private theorem reach_633 : ∃ n : ℕ, T 633 n = 1 := reach_of_iter (by decide : f^[5] 633 = 183) reach_183
private theorem reach_638 : ∃ n : ℕ, T 638 n = 1 := reach_of_iter (by decide : f^[1] 638 = 3830) reach_3830
private theorem reach_9625 : ∃ n : ℕ, T 9625 n = 1 := reach_of_iter (by decide : f^[5] 9625 = 93) reach_93
private theorem reach_1113 : ∃ n : ℕ, T 1113 n = 1 := reach_of_iter (by decide : f^[5] 1113 = 9625) reach_9625
private theorem reach_3860 : ∃ n : ℕ, T 3860 n = 1 := reach_of_iter (by decide : f^[5] 3860 = 1113) reach_1113
private theorem reach_643 : ∃ n : ℕ, T 643 n = 1 := reach_of_iter (by decide : f^[1] 643 = 3860) reach_3860
private theorem reach_1346 : ∃ n : ℕ, T 1346 n = 1 := reach_of_iter (by decide : f^[5] 1346 = 388) reach_388
private theorem reach_4670 : ∃ n : ℕ, T 4670 n = 1 := reach_of_iter (by decide : f^[5] 4670 = 1346) reach_1346
private theorem reach_648 : ∃ n : ℕ, T 648 n = 1 := reach_of_iter (by decide : f^[3] 648 = 4670) reach_4670
private theorem reach_653 : ∃ n : ℕ, T 653 n = 1 := reach_of_iter (by decide : f^[1] 653 = 3920) reach_3920
private theorem reach_658 : ∃ n : ℕ, T 658 n = 1 := reach_of_iter (by decide : f^[3] 658 = 158) reach_158
private theorem reach_1985 : ∃ n : ℕ, T 1985 n = 1 := reach_of_iter (by decide : f^[5] 1985 = 573) reach_573
private theorem reach_6890 : ∃ n : ℕ, T 6890 n = 1 := reach_of_iter (by decide : f^[5] 6890 = 1985) reach_1985
private theorem reach_796 : ∃ n : ℕ, T 796 n = 1 := reach_of_iter (by decide : f^[5] 796 = 6890) reach_6890
private theorem reach_663 : ∃ n : ℕ, T 663 n = 1 := reach_of_iter (by decide : f^[2] 663 = 796) reach_796
private theorem reach_668 : ∃ n : ℕ, T 668 n = 1 := reach_of_iter (by decide : f^[1] 668 = 4010) reach_4010
private theorem reach_808 : ∃ n : ℕ, T 808 n = 1 := reach_of_iter (by decide : f^[5] 808 = 233) reach_233
private theorem reach_673 : ∃ n : ℕ, T 673 n = 1 := reach_of_iter (by decide : f^[2] 673 = 808) reach_808
private theorem reach_1173 : ∃ n : ℕ, T 1173 n = 1 := reach_of_iter (by decide : f^[5] 1173 = 338) reach_338
private theorem reach_4070 : ∃ n : ℕ, T 4070 n = 1 := reach_of_iter (by decide : f^[5] 4070 = 1173) reach_1173
private theorem reach_678 : ∃ n : ℕ, T 678 n = 1 := reach_of_iter (by decide : f^[1] 678 = 4070) reach_4070
private theorem reach_4100 : ∃ n : ℕ, T 4100 n = 1 := reach_of_iter (by decide : f^[5] 4100 = 1185) reach_1185
private theorem reach_683 : ∃ n : ℕ, T 683 n = 1 := reach_of_iter (by decide : f^[1] 683 = 4100) reach_4100
private theorem reach_688 : ∃ n : ℕ, T 688 n = 1 := reach_of_iter (by decide : f^[3] 688 = 4960) reach_4960
private theorem reach_357 : ∃ n : ℕ, T 357 n = 1 := reach_of_iter (by decide : f^[5] 357 = 103) reach_103
private theorem reach_1239 : ∃ n : ℕ, T 1239 n = 1 := reach_of_iter (by decide : f^[5] 1239 = 357) reach_357
private theorem reach_4301 : ∃ n : ℕ, T 4301 n = 1 := reach_of_iter (by decide : f^[5] 4301 = 1239) reach_1239
private theorem reach_14930 : ∃ n : ℕ, T 14930 n = 1 := reach_of_iter (by decide : f^[5] 14930 = 4301) reach_4301
private theorem reach_1727 : ∃ n : ℕ, T 1727 n = 1 := reach_of_iter (by decide : f^[5] 1727 = 14930) reach_14930
private theorem reach_5995 : ∃ n : ℕ, T 5995 n = 1 := reach_of_iter (by decide : f^[5] 5995 = 1727) reach_1727
private theorem reach_693 : ∃ n : ℕ, T 693 n = 1 := reach_of_iter (by decide : f^[5] 693 = 5995) reach_5995
private theorem reach_1216 : ∃ n : ℕ, T 1216 n = 1 := reach_of_iter (by decide : f^[5] 1216 = 351) reach_351
private theorem reach_4220 : ∃ n : ℕ, T 4220 n = 1 := reach_of_iter (by decide : f^[5] 4220 = 1216) reach_1216
private theorem reach_703 : ∃ n : ℕ, T 703 n = 1 := reach_of_iter (by decide : f^[1] 703 = 4220) reach_4220
private theorem reach_850 : ∃ n : ℕ, T 850 n = 1 := reach_of_iter (by decide : f^[5] 850 = 250) reach_250
private theorem reach_708 : ∃ n : ℕ, T 708 n = 1 := reach_of_iter (by decide : f^[2] 708 = 850) reach_850
private theorem reach_529 : ∃ n : ℕ, T 529 n = 1 := reach_of_iter (by decide : f^[5] 529 = 153) reach_153
private theorem reach_55100 : ∃ n : ℕ, T 55100 n = 1 := reach_of_iter (by decide : f^[5] 55100 = 529) reach_529
private theorem reach_6376 : ∃ n : ℕ, T 6376 n = 1 := reach_of_iter (by decide : f^[5] 6376 = 55100) reach_55100
private theorem reach_22135 : ∃ n : ℕ, T 22135 n = 1 := reach_of_iter (by decide : f^[5] 22135 = 6376) reach_6376
private theorem reach_2561 : ∃ n : ℕ, T 2561 n = 1 := reach_of_iter (by decide : f^[5] 2561 = 22135) reach_22135
private theorem reach_8890 : ∃ n : ℕ, T 8890 n = 1 := reach_of_iter (by decide : f^[5] 8890 = 2561) reach_2561
private theorem reach_1028 : ∃ n : ℕ, T 1028 n = 1 := reach_of_iter (by decide : f^[5] 1028 = 8890) reach_8890
private theorem reach_713 : ∃ n : ℕ, T 713 n = 1 := reach_of_iter (by decide : f^[4] 713 = 1028) reach_1028
private theorem reach_718 : ∃ n : ℕ, T 718 n = 1 := reach_of_iter (by decide : f^[4] 718 = 1035) reach_1035
private theorem reach_18705 : ∃ n : ℕ, T 18705 n = 1 := reach_of_iter (by decide : f^[5] 18705 = 5390) reach_5390
private theorem reach_2164 : ∃ n : ℕ, T 2164 n = 1 := reach_of_iter (by decide : f^[5] 2164 = 18705) reach_18705
private theorem reach_7510 : ∃ n : ℕ, T 7510 n = 1 := reach_of_iter (by decide : f^[5] 7510 = 2164) reach_2164
private theorem reach_868 : ∃ n : ℕ, T 868 n = 1 := reach_of_iter (by decide : f^[5] 868 = 7510) reach_7510
private theorem reach_723 : ∃ n : ℕ, T 723 n = 1 := reach_of_iter (by decide : f^[2] 723 = 868) reach_868
private theorem reach_1120 : ∃ n : ℕ, T 1120 n = 1 := reach_of_iter (by decide : f^[5] 1120 = 323) reach_323
private theorem reach_3887 : ∃ n : ℕ, T 3887 n = 1 := reach_of_iter (by decide : f^[5] 3887 = 1120) reach_1120
private theorem reach_13495 : ∃ n : ℕ, T 13495 n = 1 := reach_of_iter (by decide : f^[5] 13495 = 3887) reach_3887
private theorem reach_46850 : ∃ n : ℕ, T 46850 n = 1 := reach_of_iter (by decide : f^[5] 46850 = 13495) reach_13495
private theorem reach_5421 : ∃ n : ℕ, T 5421 n = 1 := reach_of_iter (by decide : f^[5] 5421 = 46850) reach_46850
private theorem reach_18820 : ∃ n : ℕ, T 18820 n = 1 := reach_of_iter (by decide : f^[5] 18820 = 5421) reach_5421
private theorem reach_2177 : ∃ n : ℕ, T 2177 n = 1 := reach_of_iter (by decide : f^[5] 2177 = 18820) reach_18820
private theorem reach_7555 : ∃ n : ℕ, T 7555 n = 1 := reach_of_iter (by decide : f^[5] 7555 = 2177) reach_2177
private theorem reach_874 : ∃ n : ℕ, T 874 n = 1 := reach_of_iter (by decide : f^[5] 874 = 7555) reach_7555
private theorem reach_728 : ∃ n : ℕ, T 728 n = 1 := reach_of_iter (by decide : f^[2] 728 = 874) reach_874
private theorem reach_733 : ∃ n : ℕ, T 733 n = 1 := reach_of_iter (by decide : f^[4] 733 = 1060) reach_1060
private theorem reach_1277 : ∃ n : ℕ, T 1277 n = 1 := reach_of_iter (by decide : f^[5] 1277 = 368) reach_368
private theorem reach_4430 : ∃ n : ℕ, T 4430 n = 1 := reach_of_iter (by decide : f^[5] 4430 = 1277) reach_1277
private theorem reach_738 : ∃ n : ℕ, T 738 n = 1 := reach_of_iter (by decide : f^[1] 738 = 4430) reach_4430
private theorem reach_35450 : ∃ n : ℕ, T 35450 n = 1 := reach_of_iter (by decide : f^[5] 35450 = 10215) reach_10215
private theorem reach_4102 : ∃ n : ℕ, T 4102 n = 1 := reach_of_iter (by decide : f^[5] 4102 = 35450) reach_35450
private theorem reach_14240 : ∃ n : ℕ, T 14240 n = 1 := reach_of_iter (by decide : f^[5] 14240 = 4102) reach_4102
private theorem reach_1647 : ∃ n : ℕ, T 1647 n = 1 := reach_of_iter (by decide : f^[5] 1647 = 14240) reach_14240
private theorem reach_5716 : ∃ n : ℕ, T 5716 n = 1 := reach_of_iter (by decide : f^[5] 5716 = 1647) reach_1647
private theorem reach_19845 : ∃ n : ℕ, T 19845 n = 1 := reach_of_iter (by decide : f^[5] 19845 = 5716) reach_5716
private theorem reach_68895 : ∃ n : ℕ, T 68895 n = 1 := reach_of_iter (by decide : f^[5] 68895 = 19845) reach_19845
private theorem reach_7973 : ∃ n : ℕ, T 7973 n = 1 := reach_of_iter (by decide : f^[5] 7973 = 68895) reach_68895
private theorem reach_27680 : ∃ n : ℕ, T 27680 n = 1 := reach_of_iter (by decide : f^[5] 27680 = 7973) reach_7973
private theorem reach_3203 : ∃ n : ℕ, T 3203 n = 1 := reach_of_iter (by decide : f^[5] 3203 = 27680) reach_27680
private theorem reach_11120 : ∃ n : ℕ, T 11120 n = 1 := reach_of_iter (by decide : f^[5] 11120 = 3203) reach_3203
private theorem reach_1286 : ∃ n : ℕ, T 1286 n = 1 := reach_of_iter (by decide : f^[5] 1286 = 11120) reach_11120
private theorem reach_4460 : ∃ n : ℕ, T 4460 n = 1 := reach_of_iter (by decide : f^[5] 4460 = 1286) reach_1286
private theorem reach_743 : ∃ n : ℕ, T 743 n = 1 := reach_of_iter (by decide : f^[1] 743 = 4460) reach_4460
private theorem reach_748 : ∃ n : ℕ, T 748 n = 1 := reach_of_iter (by decide : f^[3] 748 = 5390) reach_5390
private theorem block_0_24 (q : ℕ) (hlo : 0 ≤ q) (hhi : q ≤ 24) :
    ∃ n : ℕ, T (5 * q + 3) n = 1 := by
  interval_cases q
  · exact reach_3
  · exact reach_8
  · exact reach_13
  · exact reach_18
  · exact reach_23
  · exact reach_28
  · exact reach_33
  · exact reach_38
  · exact reach_43
  · exact reach_48
  · exact reach_53
  · exact reach_58
  · exact reach_63
  · exact reach_68
  · exact reach_73
  · exact reach_78
  · exact reach_83
  · exact reach_88
  · exact reach_93
  · exact reach_98
  · exact reach_103
  · exact reach_108
  · exact reach_113
  · exact reach_118
  · exact reach_123
private theorem block_25_49 (q : ℕ) (hlo : 25 ≤ q) (hhi : q ≤ 49) :
    ∃ n : ℕ, T (5 * q + 3) n = 1 := by
  interval_cases q
  · exact reach_128
  · exact reach_133
  · exact reach_138
  · exact reach_143
  · exact reach_148
  · exact reach_153
  · exact reach_158
  · exact reach_163
  · exact reach_168
  · exact reach_173
  · exact reach_178
  · exact reach_183
  · exact reach_188
  · exact reach_193
  · exact reach_198
  · exact reach_203
  · exact reach_208
  · exact reach_213
  · exact reach_218
  · exact reach_223
  · exact reach_228
  · exact reach_233
  · exact reach_238
  · exact reach_243
  · exact reach_248
private theorem block_50_74 (q : ℕ) (hlo : 50 ≤ q) (hhi : q ≤ 74) :
    ∃ n : ℕ, T (5 * q + 3) n = 1 := by
  interval_cases q
  · exact reach_253
  · exact reach_258
  · exact reach_263
  · exact reach_268
  · exact reach_273
  · exact reach_278
  · exact reach_283
  · exact reach_288
  · exact reach_293
  · exact reach_298
  · exact reach_303
  · exact reach_308
  · exact reach_313
  · exact reach_318
  · exact reach_323
  · exact reach_328
  · exact reach_333
  · exact reach_338
  · exact reach_343
  · exact reach_348
  · exact reach_353
  · exact reach_358
  · exact reach_363
  · exact reach_368
  · exact reach_373
private theorem block_75_99 (q : ℕ) (hlo : 75 ≤ q) (hhi : q ≤ 99) :
    ∃ n : ℕ, T (5 * q + 3) n = 1 := by
  interval_cases q
  · exact reach_378
  · exact reach_383
  · exact reach_388
  · exact reach_393
  · exact reach_398
  · exact reach_403
  · exact reach_408
  · exact reach_413
  · exact reach_418
  · exact reach_423
  · exact reach_428
  · exact reach_433
  · exact reach_438
  · exact reach_443
  · exact reach_448
  · exact reach_453
  · exact reach_458
  · exact reach_463
  · exact reach_468
  · exact reach_473
  · exact reach_478
  · exact reach_483
  · exact reach_488
  · exact reach_493
  · exact reach_498
private theorem block_100_124 (q : ℕ) (hlo : 100 ≤ q) (hhi : q ≤ 124) :
    ∃ n : ℕ, T (5 * q + 3) n = 1 := by
  interval_cases q
  · exact reach_503
  · exact reach_508
  · exact reach_513
  · exact reach_518
  · exact reach_523
  · exact reach_528
  · exact reach_533
  · exact reach_538
  · exact reach_543
  · exact reach_548
  · exact reach_553
  · exact reach_558
  · exact reach_563
  · exact reach_568
  · exact reach_573
  · exact reach_578
  · exact reach_583
  · exact reach_588
  · exact reach_593
  · exact reach_598
  · exact reach_603
  · exact reach_608
  · exact reach_613
  · exact reach_618
  · exact reach_623
private theorem block_125_149 (q : ℕ) (hlo : 125 ≤ q) (hhi : q ≤ 149) :
    ∃ n : ℕ, T (5 * q + 3) n = 1 := by
  interval_cases q
  · exact reach_628
  · exact reach_633
  · exact reach_638
  · exact reach_643
  · exact reach_648
  · exact reach_653
  · exact reach_658
  · exact reach_663
  · exact reach_668
  · exact reach_673
  · exact reach_678
  · exact reach_683
  · exact reach_688
  · exact reach_693
  · exact reach_698
  · exact reach_703
  · exact reach_708
  · exact reach_713
  · exact reach_718
  · exact reach_723
  · exact reach_728
  · exact reach_733
  · exact reach_738
  · exact reach_743
  · exact reach_748
private theorem reach_of_le (m : ℕ) (hm : m ≤ 750) (hmod : m % 5 = 3) :
    ∃ n : ℕ, T m n = 1 := by
  have hmq : m = 5 * (m / 5) + 3 := by omega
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

def H1 : Prop := ∀ m : ℕ, 1 ≤ m → m ≤ 750 → m % 5 = 3 → ∃ n : ℕ, T m n = 1
def H2 : Prop := ∀ m : ℕ, 750 < m → m % 5 = 3 → ∃ n : ℕ, T m n = 1

theorem H1_holds : H1 := by
  intro m _ hm hmod
  exact reach_of_le m hm hmod

theorem main : H1 → H2 → OMA.R_oeis_a331272_R1.H3 := by
  intro h1 h2 m hm hmod
  rcases Nat.lt_or_ge 750 m with h | h
  · exact h2 m h hmod
  · exact h1 m hm h hmod

end OMA.R_oeis_a331272_R1_H3_R1
