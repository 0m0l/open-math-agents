import OMAReductions.R_oeis_a111151_R1_H2_R1_H2_R1
import Mathlib

/-
  Every n with 300171 ≤ n ≤ 300320 is a^2 + b^3 + c^4 + d^5.
  The leftover is every n > 300320.
-/

namespace OMA.R_oeis_a111151_R1_H2_R1_H2_R1_H2_R1

private theorem exists_300171 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300171 :=
  ⟨425, 41, 15, 0, by norm_num⟩
private theorem exists_300172 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300172 :=
  ⟨425, 41, 15, 1, by norm_num⟩
private theorem exists_300173 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300173 :=
  ⟨538, 22, 3, 0, by norm_num⟩
private theorem exists_300174 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300174 :=
  ⟨538, 22, 3, 1, by norm_num⟩
private theorem exists_300175 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300175 :=
  ⟨516, 31, 8, 2, by norm_num⟩
private theorem exists_300176 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300176 :=
  ⟨276, 40, 20, 0, by norm_num⟩
private theorem exists_300177 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300177 :=
  ⟨547, 7, 5, 0, by norm_num⟩
private theorem exists_300178 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300178 :=
  ⟨463, 44, 5, 0, by norm_num⟩
private theorem exists_300179 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300179 :=
  ⟨463, 44, 5, 1, by norm_num⟩
private theorem exists_300180 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300180 :=
  ⟨507, 35, 4, 0, by norm_num⟩
private theorem exists_300181 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300181 :=
  ⟨290, 60, 3, 0, by norm_num⟩
private theorem exists_300182 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300182 :=
  ⟨290, 60, 3, 1, by norm_num⟩
private theorem exists_300183 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300183 :=
  ⟨511, 29, 11, 2, by norm_num⟩
private theorem exists_300184 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300184 :=
  ⟨221, 63, 6, 0, by norm_num⟩
private theorem exists_300185 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300185 :=
  ⟨195, 64, 2, 0, by norm_num⟩
private theorem exists_300186 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300186 :=
  ⟨450, 45, 9, 0, by norm_num⟩
private theorem exists_300187 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300187 :=
  ⟨450, 45, 9, 1, by norm_num⟩
private theorem exists_300188 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300188 :=
  ⟨409, 51, 4, 0, by norm_num⟩
private theorem exists_300189 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300189 :=
  ⟨482, 34, 13, 0, by norm_num⟩
private theorem exists_300190 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300190 :=
  ⟨294, 57, 13, 0, by norm_num⟩
private theorem exists_300191 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300191 :=
  ⟨520, 31, 0, 0, by norm_num⟩
private theorem exists_300192 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300192 :=
  ⟨520, 31, 1, 0, by norm_num⟩
private theorem exists_300193 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300193 :=
  ⟨527, 12, 12, 0, by norm_num⟩
private theorem exists_300194 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300194 :=
  ⟨547, 9, 4, 0, by norm_num⟩
private theorem exists_300195 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300195 :=
  ⟨339, 57, 3, 0, by norm_num⟩
private theorem exists_300196 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300196 :=
  ⟨486, 40, 0, 0, by norm_num⟩
private theorem exists_300197 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300197 :=
  ⟨486, 40, 1, 0, by norm_num⟩
private theorem exists_300198 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300198 :=
  ⟨389, 53, 0, 0, by norm_num⟩
private theorem exists_300199 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300199 :=
  ⟨389, 53, 1, 0, by norm_num⟩
private theorem exists_300200 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300200 :=
  ⟨52, 66, 10, 0, by norm_num⟩
private theorem exists_300201 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300201 :=
  ⟨524, 25, 10, 0, by norm_num⟩
private theorem exists_300202 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300202 :=
  ⟨524, 25, 10, 1, by norm_num⟩
private theorem exists_300203 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300203 :=
  ⟨425, 41, 15, 2, by norm_num⟩
private theorem exists_300204 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300204 :=
  ⟨494, 38, 6, 0, by norm_num⟩
private theorem exists_300205 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300205 :=
  ⟨378, 30, 19, 0, by norm_num⟩
private theorem exists_300206 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300206 :=
  ⟨378, 30, 19, 1, by norm_num⟩
private theorem exists_300207 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300207 :=
  ⟨520, 31, 2, 0, by norm_num⟩
private theorem exists_300208 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300208 :=
  ⟨520, 31, 2, 1, by norm_num⟩
private theorem exists_300209 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300209 :=
  ⟨547, 10, 0, 0, by norm_num⟩
private theorem exists_300210 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300210 :=
  ⟨547, 10, 1, 0, by norm_num⟩
private theorem exists_300211 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300211 :=
  ⟨547, 10, 1, 1, by norm_num⟩
private theorem exists_300212 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300212 :=
  ⟨486, 40, 2, 0, by norm_num⟩
private theorem exists_300213 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300213 :=
  ⟨362, 52, 13, 0, by norm_num⟩
private theorem exists_300214 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300214 :=
  ⟨389, 53, 2, 0, by norm_num⟩
private theorem exists_300215 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300215 :=
  ⟨389, 53, 2, 1, by norm_num⟩
private theorem exists_300216 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300216 :=
  ⟨138, 11, 23, 0, by norm_num⟩
private theorem exists_300217 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300217 :=
  ⟨434, 45, 12, 0, by norm_num⟩
private theorem exists_300218 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300218 :=
  ⟨377, 54, 5, 0, by norm_num⟩
private theorem exists_300219 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300219 :=
  ⟨374, 7, 20, 0, by norm_num⟩
private theorem exists_300220 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300220 :=
  ⟨419, 27, 18, 0, by norm_num⟩
private theorem exists_300221 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300221 :=
  ⟨542, 18, 5, 0, by norm_num⟩
private theorem exists_300222 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300222 :=
  ⟨506, 25, 13, 0, by norm_num⟩
private theorem exists_300223 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300223 :=
  ⟨224, 63, 0, 0, by norm_num⟩
private theorem exists_300224 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300224 :=
  ⟨224, 63, 1, 0, by norm_num⟩
private theorem exists_300225 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300225 :=
  ⟨353, 56, 0, 0, by norm_num⟩
private theorem exists_300226 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300226 :=
  ⟨353, 56, 1, 0, by norm_num⟩
private theorem exists_300227 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300227 :=
  ⟨69, 25, 23, 0, by norm_num⟩
private theorem exists_300228 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300228 :=
  ⟨69, 25, 23, 1, by norm_num⟩
private theorem exists_300229 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300229 :=
  ⟨486, 40, 1, 2, by norm_num⟩
private theorem exists_300230 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300230 :=
  ⟨457, 45, 4, 0, by norm_num⟩
private theorem exists_300231 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300231 :=
  ⟨325, 5, 21, 0, by norm_num⟩
private theorem exists_300232 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300232 :=
  ⟨12, 58, 18, 0, by norm_num⟩
private theorem exists_300233 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300233 :=
  ⟨449, 46, 6, 0, by norm_num⟩
private theorem exists_300234 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300234 :=
  ⟨427, 49, 4, 0, by norm_num⟩
private theorem exists_300235 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300235 :=
  ⟨450, 39, 14, 0, by norm_num⟩
private theorem exists_300236 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300236 :=
  ⟨450, 39, 14, 1, by norm_num⟩
private theorem exists_300237 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300237 :=
  ⟨378, 30, 19, 2, by norm_num⟩
private theorem exists_300238 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300238 :=
  ⟨541, 17, 7, 3, by norm_num⟩
private theorem exists_300239 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300239 :=
  ⟨224, 63, 2, 0, by norm_num⟩
private theorem exists_300240 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300240 :=
  ⟨288, 60, 6, 0, by norm_num⟩
private theorem exists_300241 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300241 :=
  ⟨353, 56, 2, 0, by norm_num⟩
private theorem exists_300242 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300242 :=
  ⟨541, 10, 9, 0, by norm_num⟩
private theorem exists_300243 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300243 :=
  ⟨308, 59, 0, 0, by norm_num⟩
private theorem exists_300244 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300244 :=
  ⟨308, 59, 1, 0, by norm_num⟩
private theorem exists_300245 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300245 :=
  ⟨308, 59, 1, 1, by norm_num⟩
private theorem exists_300246 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300246 :=
  ⟨263, 61, 8, 0, by norm_num⟩
private theorem exists_300247 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300247 :=
  ⟨441, 45, 11, 0, by norm_num⟩
private theorem exists_300248 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300248 :=
  ⟨544, 6, 8, 0, by norm_num⟩
private theorem exists_300249 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300249 :=
  ⟨528, 9, 12, 0, by norm_num⟩
private theorem exists_300250 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300250 :=
  ⟨195, 64, 3, 0, by norm_num⟩
private theorem exists_300251 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300251 :=
  ⟨170, 55, 18, 0, by norm_num⟩
private theorem exists_300252 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300252 :=
  ⟨427, 43, 14, 0, by norm_num⟩
private theorem exists_300253 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300253 :=
  ⟨307, 59, 5, 0, by norm_num⟩
private theorem exists_300254 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300254 :=
  ⟨307, 59, 5, 1, by norm_num⟩
private theorem exists_300255 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300255 :=
  ⟨438, 35, 16, 0, by norm_num⟩
private theorem exists_300256 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300256 :=
  ⟨320, 15, 21, 0, by norm_num⟩
private theorem exists_300257 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300257 :=
  ⟨156, 65, 6, 0, by norm_num⟩
private theorem exists_300258 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300258 :=
  ⟨465, 8, 17, 0, by norm_num⟩
private theorem exists_300259 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300259 :=
  ⟨308, 59, 2, 0, by norm_num⟩
private theorem exists_300260 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300260 :=
  ⟨397, 51, 10, 0, by norm_num⟩
private theorem exists_300261 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300261 :=
  ⟨524, 29, 6, 0, by norm_num⟩
private theorem exists_300262 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300262 :=
  ⟨293, 53, 16, 0, by norm_num⟩
private theorem exists_300263 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300263 :=
  ⟨493, 37, 9, 0, by norm_num⟩
private theorem exists_300264 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300264 :=
  ⟨454, 43, 11, 0, by norm_num⟩
private theorem exists_300265 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300265 :=
  ⟨113, 66, 0, 0, by norm_num⟩
private theorem exists_300266 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300266 :=
  ⟨113, 66, 1, 0, by norm_num⟩
private theorem exists_300267 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300267 :=
  ⟨113, 66, 1, 1, by norm_num⟩
private theorem exists_300268 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300268 :=
  ⟨466, 26, 16, 0, by norm_num⟩
private theorem exists_300269 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300269 :=
  ⟨314, 58, 9, 0, by norm_num⟩
private theorem exists_300270 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300270 :=
  ⟨525, 29, 4, 0, by norm_num⟩
private theorem exists_300271 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300271 :=
  ⟨525, 29, 4, 1, by norm_num⟩
private theorem exists_300272 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300272 :=
  ⟨520, 31, 3, 0, by norm_num⟩
private theorem exists_300273 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300273 :=
  ⟨203, 62, 12, 0, by norm_num⟩
private theorem exists_300274 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300274 :=
  ⟨386, 53, 7, 0, by norm_num⟩
private theorem exists_300275 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300275 :=
  ⟨370, 15, 20, 0, by norm_num⟩
private theorem exists_300276 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300276 :=
  ⟨534, 24, 6, 0, by norm_num⟩
private theorem exists_300277 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300277 :=
  ⟨486, 40, 3, 0, by norm_num⟩
private theorem exists_300278 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300278 :=
  ⟨486, 40, 3, 1, by norm_num⟩
private theorem exists_300279 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300279 :=
  ⟨389, 53, 3, 0, by norm_num⟩
private theorem exists_300280 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300280 :=
  ⟨389, 53, 3, 1, by norm_num⟩
private theorem exists_300281 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300281 :=
  ⟨113, 66, 2, 0, by norm_num⟩
private theorem exists_300282 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300282 :=
  ⟨481, 41, 0, 0, by norm_num⟩
private theorem exists_300283 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300283 :=
  ⟨481, 41, 1, 0, by norm_num⟩
private theorem exists_300284 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300284 :=
  ⟨528, 19, 11, 0, by norm_num⟩
private theorem exists_300285 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300285 :=
  ⟨454, 22, 17, 0, by norm_num⟩
private theorem exists_300286 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300286 :=
  ⟨454, 22, 17, 1, by norm_num⟩
private theorem exists_300287 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300287 :=
  ⟨438, 35, 16, 2, by norm_num⟩
private theorem exists_300288 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300288 :=
  ⟨544, 16, 4, 0, by norm_num⟩
private theorem exists_300289 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300289 :=
  ⟨209, 63, 9, 0, by norm_num⟩
private theorem exists_300290 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300290 :=
  ⟨547, 10, 3, 0, by norm_num⟩
private theorem exists_300291 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300291 :=
  ⟨105, 65, 11, 0, by norm_num⟩
private theorem exists_300292 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300292 :=
  ⟨520, 11, 13, 0, by norm_num⟩
private theorem exists_300293 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300293 :=
  ⟨520, 11, 13, 1, by norm_num⟩
private theorem exists_300294 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300294 :=
  ⟨293, 53, 16, 2, by norm_num⟩
private theorem exists_300295 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300295 :=
  ⟨493, 37, 9, 2, by norm_num⟩
private theorem exists_300296 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300296 :=
  ⟨112, 66, 4, 0, by norm_num⟩
private theorem exists_300297 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300297 :=
  ⟨112, 66, 4, 1, by norm_num⟩
private theorem exists_300298 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300298 :=
  ⟨481, 41, 2, 0, by norm_num⟩
private theorem exists_300299 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300299 :=
  ⟨82, 39, 22, 0, by norm_num⟩
private theorem exists_300300 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300300 :=
  ⟨505, 19, 14, 0, by norm_num⟩
private theorem exists_300301 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300301 :=
  ⟨505, 35, 7, 0, by norm_num⟩
private theorem exists_300302 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300302 :=
  ⟨379, 45, 16, 0, by norm_num⟩
private theorem exists_300303 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300303 :=
  ⟨379, 45, 16, 1, by norm_num⟩
private theorem exists_300304 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300304 :=
  ⟨548, 0, 0, 0, by norm_num⟩
private theorem exists_300305 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300305 :=
  ⟨548, 1, 0, 0, by norm_num⟩
private theorem exists_300306 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300306 :=
  ⟨548, 1, 1, 0, by norm_num⟩
private theorem exists_300307 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300307 :=
  ⟨548, 1, 1, 1, by norm_num⟩
private theorem exists_300308 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300308 :=
  ⟨398, 52, 6, 0, by norm_num⟩
private theorem exists_300309 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300309 :=
  ⟨534, 8, 11, 0, by norm_num⟩
private theorem exists_300310 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300310 :=
  ⟨534, 8, 11, 1, by norm_num⟩
private theorem exists_300311 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300311 :=
  ⟨306, 59, 6, 0, by norm_num⟩
private theorem exists_300312 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300312 :=
  ⟨548, 2, 0, 0, by norm_num⟩
private theorem exists_300313 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300313 :=
  ⟨546, 13, 0, 0, by norm_num⟩
private theorem exists_300314 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300314 :=
  ⟨546, 13, 1, 0, by norm_num⟩
private theorem exists_300315 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300315 :=
  ⟨468, 35, 14, 0, by norm_num⟩
private theorem exists_300316 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300316 :=
  ⟨370, 50, 14, 0, by norm_num⟩
private theorem exists_300317 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300317 :=
  ⟨143, 3, 23, 0, by norm_num⟩
private theorem exists_300318 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300318 :=
  ⟨143, 3, 23, 1, by norm_num⟩
private theorem exists_300319 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300319 :=
  ⟨523, 29, 7, 0, by norm_num⟩
private theorem exists_300320 : ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300320 :=
  ⟨548, 0, 2, 0, by norm_num⟩
private theorem exists_block_300171_300190 (n : ℕ) (hlo : 300171 ≤ n) (hhi : n ≤ 300190) :
    ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = n := by
  interval_cases n
  · exact exists_300171
  · exact exists_300172
  · exact exists_300173
  · exact exists_300174
  · exact exists_300175
  · exact exists_300176
  · exact exists_300177
  · exact exists_300178
  · exact exists_300179
  · exact exists_300180
  · exact exists_300181
  · exact exists_300182
  · exact exists_300183
  · exact exists_300184
  · exact exists_300185
  · exact exists_300186
  · exact exists_300187
  · exact exists_300188
  · exact exists_300189
  · exact exists_300190
private theorem exists_block_300191_300210 (n : ℕ) (hlo : 300191 ≤ n) (hhi : n ≤ 300210) :
    ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = n := by
  interval_cases n
  · exact exists_300191
  · exact exists_300192
  · exact exists_300193
  · exact exists_300194
  · exact exists_300195
  · exact exists_300196
  · exact exists_300197
  · exact exists_300198
  · exact exists_300199
  · exact exists_300200
  · exact exists_300201
  · exact exists_300202
  · exact exists_300203
  · exact exists_300204
  · exact exists_300205
  · exact exists_300206
  · exact exists_300207
  · exact exists_300208
  · exact exists_300209
  · exact exists_300210
private theorem exists_block_300211_300230 (n : ℕ) (hlo : 300211 ≤ n) (hhi : n ≤ 300230) :
    ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = n := by
  interval_cases n
  · exact exists_300211
  · exact exists_300212
  · exact exists_300213
  · exact exists_300214
  · exact exists_300215
  · exact exists_300216
  · exact exists_300217
  · exact exists_300218
  · exact exists_300219
  · exact exists_300220
  · exact exists_300221
  · exact exists_300222
  · exact exists_300223
  · exact exists_300224
  · exact exists_300225
  · exact exists_300226
  · exact exists_300227
  · exact exists_300228
  · exact exists_300229
  · exact exists_300230
private theorem exists_block_300231_300250 (n : ℕ) (hlo : 300231 ≤ n) (hhi : n ≤ 300250) :
    ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = n := by
  interval_cases n
  · exact exists_300231
  · exact exists_300232
  · exact exists_300233
  · exact exists_300234
  · exact exists_300235
  · exact exists_300236
  · exact exists_300237
  · exact exists_300238
  · exact exists_300239
  · exact exists_300240
  · exact exists_300241
  · exact exists_300242
  · exact exists_300243
  · exact exists_300244
  · exact exists_300245
  · exact exists_300246
  · exact exists_300247
  · exact exists_300248
  · exact exists_300249
  · exact exists_300250
private theorem exists_block_300251_300270 (n : ℕ) (hlo : 300251 ≤ n) (hhi : n ≤ 300270) :
    ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = n := by
  interval_cases n
  · exact exists_300251
  · exact exists_300252
  · exact exists_300253
  · exact exists_300254
  · exact exists_300255
  · exact exists_300256
  · exact exists_300257
  · exact exists_300258
  · exact exists_300259
  · exact exists_300260
  · exact exists_300261
  · exact exists_300262
  · exact exists_300263
  · exact exists_300264
  · exact exists_300265
  · exact exists_300266
  · exact exists_300267
  · exact exists_300268
  · exact exists_300269
  · exact exists_300270
private theorem exists_block_300271_300290 (n : ℕ) (hlo : 300271 ≤ n) (hhi : n ≤ 300290) :
    ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = n := by
  interval_cases n
  · exact exists_300271
  · exact exists_300272
  · exact exists_300273
  · exact exists_300274
  · exact exists_300275
  · exact exists_300276
  · exact exists_300277
  · exact exists_300278
  · exact exists_300279
  · exact exists_300280
  · exact exists_300281
  · exact exists_300282
  · exact exists_300283
  · exact exists_300284
  · exact exists_300285
  · exact exists_300286
  · exact exists_300287
  · exact exists_300288
  · exact exists_300289
  · exact exists_300290
private theorem exists_block_300291_300310 (n : ℕ) (hlo : 300291 ≤ n) (hhi : n ≤ 300310) :
    ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = n := by
  interval_cases n
  · exact exists_300291
  · exact exists_300292
  · exact exists_300293
  · exact exists_300294
  · exact exists_300295
  · exact exists_300296
  · exact exists_300297
  · exact exists_300298
  · exact exists_300299
  · exact exists_300300
  · exact exists_300301
  · exact exists_300302
  · exact exists_300303
  · exact exists_300304
  · exact exists_300305
  · exact exists_300306
  · exact exists_300307
  · exact exists_300308
  · exact exists_300309
  · exact exists_300310
private theorem exists_block_300311_300320 (n : ℕ) (hlo : 300311 ≤ n) (hhi : n ≤ 300320) :
    ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = n := by
  interval_cases n
  · exact exists_300311
  · exact exists_300312
  · exact exists_300313
  · exact exists_300314
  · exact exists_300315
  · exact exists_300316
  · exact exists_300317
  · exact exists_300318
  · exact exists_300319
  · exact exists_300320

private theorem exists_of_range (n : ℕ) (hn : 300170 < n) (hN : n ≤ 300320) :
    ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = n := by
  rcases Nat.lt_or_ge n 300191 with h300191 | h300191
  · exact exists_block_300171_300190 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h300191)
  rcases Nat.lt_or_ge n 300211 with h300211 | h300211
  · exact exists_block_300191_300210 n h300191 (Nat.lt_succ_iff.mp h300211)
  rcases Nat.lt_or_ge n 300231 with h300231 | h300231
  · exact exists_block_300211_300230 n h300211 (Nat.lt_succ_iff.mp h300231)
  rcases Nat.lt_or_ge n 300251 with h300251 | h300251
  · exact exists_block_300231_300250 n h300231 (Nat.lt_succ_iff.mp h300251)
  rcases Nat.lt_or_ge n 300271 with h300271 | h300271
  · exact exists_block_300251_300270 n h300251 (Nat.lt_succ_iff.mp h300271)
  rcases Nat.lt_or_ge n 300291 with h300291 | h300291
  · exact exists_block_300271_300290 n h300271 (Nat.lt_succ_iff.mp h300291)
  rcases Nat.lt_or_ge n 300311 with h300311 | h300311
  · exact exists_block_300291_300310 n h300291 (Nat.lt_succ_iff.mp h300311)
  exact exists_block_300311_300320 n h300311 hN

def H1 : Prop :=
  ∀ n : ℕ, 300170 < n → n ≤ 300320 →
    ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = n

def H2 : Prop :=
  ∀ n : ℕ, 300320 < n →
    ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = n

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a111151_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hgt
  by_cases hle : n ≤ 300320
  · exact h1 n hgt hle
  · exact h2 n (Nat.lt_of_not_ge hle)

end OMA.R_oeis_a111151_R1_H2_R1_H2_R1_H2_R1
