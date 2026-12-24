import OMAReductions.R_oeis_a291191_R2_H3_R1
import Mathlib

/-! Threshold split for H2 of oeis-a291191.R2.H3.R1 at n = 310 (cases in [161, 310]). -/

namespace OMA.R_oeis_a291191_R2_H3_R1_H2_R1

private theorem exists_161 (ho : Odd 161) :
    ∃ x y z w : ℕ, 161 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 12, 1, 4, by norm_num, by norm_num⟩
private theorem exists_162 (ho : Odd 162) :
    ∃ x y z w : ℕ, 162 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_163 (ho : Odd 163) :
    ∃ x y z w : ℕ, 163 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨1, 9, 0, 9, by norm_num, by norm_num⟩
private theorem exists_164 (ho : Odd 164) :
    ∃ x y z w : ℕ, 164 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_165 (ho : Odd 165) :
    ∃ x y z w : ℕ, 165 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨1, 10, 0, 8, by norm_num, by norm_num⟩
private theorem exists_166 (ho : Odd 166) :
    ∃ x y z w : ℕ, 166 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_167 (ho : Odd 167) :
    ∃ x y z w : ℕ, 167 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨7, 9, 1, 6, by norm_num, by norm_num⟩
private theorem exists_168 (ho : Odd 168) :
    ∃ x y z w : ℕ, 168 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_169 (ho : Odd 169) :
    ∃ x y z w : ℕ, 169 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 12, 0, 5, by norm_num, by norm_num⟩
private theorem exists_170 (ho : Odd 170) :
    ∃ x y z w : ℕ, 170 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_171 (ho : Odd 171) :
    ∃ x y z w : ℕ, 171 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 11, 1, 7, by norm_num, by norm_num⟩
private theorem exists_172 (ho : Odd 172) :
    ∃ x y z w : ℕ, 172 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_173 (ho : Odd 173) :
    ∃ x y z w : ℕ, 173 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨3, 10, 0, 8, by norm_num, by norm_num⟩
private theorem exists_174 (ho : Odd 174) :
    ∃ x y z w : ℕ, 174 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_175 (ho : Odd 175) :
    ∃ x y z w : ℕ, 175 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨2, 11, 1, 7, by norm_num, by norm_num⟩
private theorem exists_176 (ho : Odd 176) :
    ∃ x y z w : ℕ, 176 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_177 (ho : Odd 177) :
    ∃ x y z w : ℕ, 177 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 13, 2, 2, by norm_num, by norm_num⟩
private theorem exists_178 (ho : Odd 178) :
    ∃ x y z w : ℕ, 178 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_179 (ho : Odd 179) :
    ∃ x y z w : ℕ, 179 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 13, 1, 3, by norm_num, by norm_num⟩
private theorem exists_180 (ho : Odd 180) :
    ∃ x y z w : ℕ, 180 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_181 (ho : Odd 181) :
    ∃ x y z w : ℕ, 181 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 10, 0, 9, by norm_num, by norm_num⟩
private theorem exists_182 (ho : Odd 182) :
    ∃ x y z w : ℕ, 182 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_183 (ho : Odd 183) :
    ∃ x y z w : ℕ, 183 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨3, 11, 2, 7, by norm_num, by norm_num⟩
private theorem exists_184 (ho : Odd 184) :
    ∃ x y z w : ℕ, 184 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_185 (ho : Odd 185) :
    ∃ x y z w : ℕ, 185 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 11, 0, 8, by norm_num, by norm_num⟩
private theorem exists_186 (ho : Odd 186) :
    ∃ x y z w : ℕ, 186 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_187 (ho : Odd 187) :
    ∃ x y z w : ℕ, 187 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨5, 9, 0, 9, by norm_num, by norm_num⟩
private theorem exists_188 (ho : Odd 188) :
    ∃ x y z w : ℕ, 188 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_189 (ho : Odd 189) :
    ∃ x y z w : ℕ, 189 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨2, 11, 0, 8, by norm_num, by norm_num⟩
private theorem exists_190 (ho : Odd 190) :
    ∃ x y z w : ℕ, 190 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_191 (ho : Odd 191) :
    ∃ x y z w : ℕ, 191 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨3, 9, 1, 10, by norm_num, by norm_num⟩
private theorem exists_192 (ho : Odd 192) :
    ∃ x y z w : ℕ, 192 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_193 (ho : Odd 193) :
    ∃ x y z w : ℕ, 193 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨2, 12, 3, 6, by norm_num, by norm_num⟩
private theorem exists_194 (ho : Odd 194) :
    ∃ x y z w : ℕ, 194 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_195 (ho : Odd 195) :
    ∃ x y z w : ℕ, 195 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨1, 12, 1, 7, by norm_num, by norm_num⟩
private theorem exists_196 (ho : Odd 196) :
    ∃ x y z w : ℕ, 196 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_197 (ho : Odd 197) :
    ∃ x y z w : ℕ, 197 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨4, 10, 0, 9, by norm_num, by norm_num⟩
private theorem exists_198 (ho : Odd 198) :
    ∃ x y z w : ℕ, 198 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_199 (ho : Odd 199) :
    ∃ x y z w : ℕ, 199 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨7, 10, 1, 7, by norm_num, by norm_num⟩
private theorem exists_200 (ho : Odd 200) :
    ∃ x y z w : ℕ, 200 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_201 (ho : Odd 201) :
    ∃ x y z w : ℕ, 201 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 13, 4, 4, by norm_num, by norm_num⟩
private theorem exists_202 (ho : Odd 202) :
    ∃ x y z w : ℕ, 202 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_203 (ho : Odd 203) :
    ∃ x y z w : ℕ, 203 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 13, 3, 5, by norm_num, by norm_num⟩
private theorem exists_204 (ho : Odd 204) :
    ∃ x y z w : ℕ, 204 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_205 (ho : Odd 205) :
    ∃ x y z w : ℕ, 205 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 14, 0, 3, by norm_num, by norm_num⟩
private theorem exists_206 (ho : Odd 206) :
    ∃ x y z w : ℕ, 206 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_207 (ho : Odd 207) :
    ∃ x y z w : ℕ, 207 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨3, 13, 2, 5, by norm_num, by norm_num⟩
private theorem exists_208 (ho : Odd 208) :
    ∃ x y z w : ℕ, 208 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_209 (ho : Odd 209) :
    ∃ x y z w : ℕ, 209 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 13, 2, 6, by norm_num, by norm_num⟩
private theorem exists_210 (ho : Odd 210) :
    ∃ x y z w : ℕ, 210 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_211 (ho : Odd 211) :
    ∃ x y z w : ℕ, 211 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨1, 13, 4, 5, by norm_num, by norm_num⟩
private theorem exists_212 (ho : Odd 212) :
    ∃ x y z w : ℕ, 212 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_213 (ho : Odd 213) :
    ∃ x y z w : ℕ, 213 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨2, 12, 1, 8, by norm_num, by norm_num⟩
private theorem exists_214 (ho : Odd 214) :
    ∃ x y z w : ℕ, 214 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_215 (ho : Odd 215) :
    ∃ x y z w : ℕ, 215 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨1, 13, 3, 6, by norm_num, by norm_num⟩
private theorem exists_216 (ho : Odd 216) :
    ∃ x y z w : ℕ, 216 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_217 (ho : Odd 217) :
    ∃ x y z w : ℕ, 217 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 12, 3, 8, by norm_num, by norm_num⟩
private theorem exists_218 (ho : Odd 218) :
    ∃ x y z w : ℕ, 218 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_219 (ho : Odd 219) :
    ∃ x y z w : ℕ, 219 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 13, 1, 7, by norm_num, by norm_num⟩
private theorem exists_220 (ho : Odd 220) :
    ∃ x y z w : ℕ, 220 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_221 (ho : Odd 221) :
    ∃ x y z w : ℕ, 221 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨5, 12, 4, 6, by norm_num, by norm_num⟩
private theorem exists_222 (ho : Odd 222) :
    ∃ x y z w : ℕ, 222 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_223 (ho : Odd 223) :
    ∃ x y z w : ℕ, 223 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨1, 13, 2, 7, by norm_num, by norm_num⟩
private theorem exists_224 (ho : Odd 224) :
    ∃ x y z w : ℕ, 224 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_225 (ho : Odd 225) :
    ∃ x y z w : ℕ, 225 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨2, 14, 3, 4, by norm_num, by norm_num⟩
private theorem exists_226 (ho : Odd 226) :
    ∃ x y z w : ℕ, 226 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_227 (ho : Odd 227) :
    ∃ x y z w : ℕ, 227 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨1, 15, 0, 1, by norm_num, by norm_num⟩
private theorem exists_228 (ho : Odd 228) :
    ∃ x y z w : ℕ, 228 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_229 (ho : Odd 229) :
    ∃ x y z w : ℕ, 229 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨2, 12, 0, 9, by norm_num, by norm_num⟩
private theorem exists_230 (ho : Odd 230) :
    ∃ x y z w : ℕ, 230 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_231 (ho : Odd 231) :
    ∃ x y z w : ℕ, 231 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨1, 15, 1, 2, by norm_num, by norm_num⟩
private theorem exists_232 (ho : Odd 232) :
    ∃ x y z w : ℕ, 232 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_233 (ho : Odd 233) :
    ∃ x y z w : ℕ, 233 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 13, 0, 8, by norm_num, by norm_num⟩
private theorem exists_234 (ho : Odd 234) :
    ∃ x y z w : ℕ, 234 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_235 (ho : Odd 235) :
    ∃ x y z w : ℕ, 235 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨1, 13, 1, 8, by norm_num, by norm_num⟩
private theorem exists_236 (ho : Odd 236) :
    ∃ x y z w : ℕ, 236 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_237 (ho : Odd 237) :
    ∃ x y z w : ℕ, 237 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 14, 4, 5, by norm_num, by norm_num⟩
private theorem exists_238 (ho : Odd 238) :
    ∃ x y z w : ℕ, 238 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_239 (ho : Odd 239) :
    ∃ x y z w : ℕ, 239 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨3, 14, 3, 5, by norm_num, by norm_num⟩
private theorem exists_240 (ho : Odd 240) :
    ∃ x y z w : ℕ, 240 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_241 (ho : Odd 241) :
    ∃ x y z w : ℕ, 241 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 14, 3, 6, by norm_num, by norm_num⟩
private theorem exists_242 (ho : Odd 242) :
    ∃ x y z w : ℕ, 242 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_243 (ho : Odd 243) :
    ∃ x y z w : ℕ, 243 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨1, 11, 0, 11, by norm_num, by norm_num⟩
private theorem exists_244 (ho : Odd 244) :
    ∃ x y z w : ℕ, 244 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_245 (ho : Odd 245) :
    ∃ x y z w : ℕ, 245 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 12, 1, 10, by norm_num, by norm_num⟩
private theorem exists_246 (ho : Odd 246) :
    ∃ x y z w : ℕ, 246 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_247 (ho : Odd 247) :
    ∃ x y z w : ℕ, 247 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨3, 15, 2, 3, by norm_num, by norm_num⟩
private theorem exists_248 (ho : Odd 248) :
    ∃ x y z w : ℕ, 248 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_249 (ho : Odd 249) :
    ∃ x y z w : ℕ, 249 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 14, 2, 7, by norm_num, by norm_num⟩
private theorem exists_250 (ho : Odd 250) :
    ∃ x y z w : ℕ, 250 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_251 (ho : Odd 251) :
    ∃ x y z w : ℕ, 251 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨1, 13, 0, 9, by norm_num, by norm_num⟩
private theorem exists_252 (ho : Odd 252) :
    ∃ x y z w : ℕ, 252 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_253 (ho : Odd 253) :
    ∃ x y z w : ℕ, 253 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨4, 13, 2, 8, by norm_num, by norm_num⟩
private theorem exists_254 (ho : Odd 254) :
    ∃ x y z w : ℕ, 254 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_255 (ho : Odd 255) :
    ∃ x y z w : ℕ, 255 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨1, 15, 2, 5, by norm_num, by norm_num⟩
private theorem exists_256 (ho : Odd 256) :
    ∃ x y z w : ℕ, 256 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_257 (ho : Odd 257) :
    ∃ x y z w : ℕ, 257 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 16, 0, 1, by norm_num, by norm_num⟩
private theorem exists_258 (ho : Odd 258) :
    ∃ x y z w : ℕ, 258 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_259 (ho : Odd 259) :
    ∃ x y z w : ℕ, 259 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨3, 15, 0, 5, by norm_num, by norm_num⟩
private theorem exists_260 (ho : Odd 260) :
    ∃ x y z w : ℕ, 260 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_261 (ho : Odd 261) :
    ∃ x y z w : ℕ, 261 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 14, 1, 8, by norm_num, by norm_num⟩
private theorem exists_262 (ho : Odd 262) :
    ∃ x y z w : ℕ, 262 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_263 (ho : Odd 263) :
    ∃ x y z w : ℕ, 263 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨1, 15, 1, 6, by norm_num, by norm_num⟩
private theorem exists_264 (ho : Odd 264) :
    ∃ x y z w : ℕ, 264 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_265 (ho : Odd 265) :
    ∃ x y z w : ℕ, 265 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 16, 0, 3, by norm_num, by norm_num⟩
private theorem exists_266 (ho : Odd 266) :
    ∃ x y z w : ℕ, 266 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_267 (ho : Odd 267) :
    ∃ x y z w : ℕ, 267 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨4, 13, 1, 9, by norm_num, by norm_num⟩
private theorem exists_268 (ho : Odd 268) :
    ∃ x y z w : ℕ, 268 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_269 (ho : Odd 269) :
    ∃ x y z w : ℕ, 269 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨2, 15, 2, 6, by norm_num, by norm_num⟩
private theorem exists_270 (ho : Odd 270) :
    ∃ x y z w : ℕ, 270 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_271 (ho : Odd 271) :
    ∃ x y z w : ℕ, 271 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨3, 15, 1, 6, by norm_num, by norm_num⟩
private theorem exists_272 (ho : Odd 272) :
    ∃ x y z w : ℕ, 272 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_273 (ho : Odd 273) :
    ∃ x y z w : ℕ, 273 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨3, 14, 2, 8, by norm_num, by norm_num⟩
private theorem exists_274 (ho : Odd 274) :
    ∃ x y z w : ℕ, 274 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_275 (ho : Odd 275) :
    ∃ x y z w : ℕ, 275 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨1, 15, 0, 7, by norm_num, by norm_num⟩
private theorem exists_276 (ho : Odd 276) :
    ∃ x y z w : ℕ, 276 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_277 (ho : Odd 277) :
    ∃ x y z w : ℕ, 277 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 14, 0, 9, by norm_num, by norm_num⟩
private theorem exists_278 (ho : Odd 278) :
    ∃ x y z w : ℕ, 278 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_279 (ho : Odd 279) :
    ∃ x y z w : ℕ, 279 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨2, 15, 1, 7, by norm_num, by norm_num⟩
private theorem exists_280 (ho : Odd 280) :
    ∃ x y z w : ℕ, 280 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_281 (ho : Odd 281) :
    ∃ x y z w : ℕ, 281 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 16, 3, 4, by norm_num, by norm_num⟩
private theorem exists_282 (ho : Odd 282) :
    ∃ x y z w : ℕ, 282 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_283 (ho : Odd 283) :
    ∃ x y z w : ℕ, 283 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨3, 15, 0, 7, by norm_num, by norm_num⟩
private theorem exists_284 (ho : Odd 284) :
    ∃ x y z w : ℕ, 284 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_285 (ho : Odd 285) :
    ∃ x y z w : ℕ, 285 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 16, 2, 5, by norm_num, by norm_num⟩
private theorem exists_286 (ho : Odd 286) :
    ∃ x y z w : ℕ, 286 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_287 (ho : Odd 287) :
    ∃ x y z w : ℕ, 287 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨2, 15, 3, 7, by norm_num, by norm_num⟩
private theorem exists_288 (ho : Odd 288) :
    ∃ x y z w : ℕ, 288 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_289 (ho : Odd 289) :
    ∃ x y z w : ℕ, 289 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨1, 16, 4, 4, by norm_num, by norm_num⟩
private theorem exists_290 (ho : Odd 290) :
    ∃ x y z w : ℕ, 290 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_291 (ho : Odd 291) :
    ∃ x y z w : ℕ, 291 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨1, 16, 3, 5, by norm_num, by norm_num⟩
private theorem exists_292 (ho : Odd 292) :
    ∃ x y z w : ℕ, 292 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_293 (ho : Odd 293) :
    ∃ x y z w : ℕ, 293 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 16, 1, 6, by norm_num, by norm_num⟩
private theorem exists_294 (ho : Odd 294) :
    ∃ x y z w : ℕ, 294 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_295 (ho : Odd 295) :
    ∃ x y z w : ℕ, 295 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨3, 14, 3, 9, by norm_num, by norm_num⟩
private theorem exists_296 (ho : Odd 296) :
    ∃ x y z w : ℕ, 296 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_297 (ho : Odd 297) :
    ∃ x y z w : ℕ, 297 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨1, 16, 2, 6, by norm_num, by norm_num⟩
private theorem exists_298 (ho : Odd 298) :
    ∃ x y z w : ℕ, 298 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_299 (ho : Odd 299) :
    ∃ x y z w : ℕ, 299 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨4, 15, 3, 7, by norm_num, by norm_num⟩
private theorem exists_300 (ho : Odd 300) :
    ∃ x y z w : ℕ, 300 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_301 (ho : Odd 301) :
    ∃ x y z w : ℕ, 301 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨2, 15, 6, 6, by norm_num, by norm_num⟩
private theorem exists_302 (ho : Odd 302) :
    ∃ x y z w : ℕ, 302 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_303 (ho : Odd 303) :
    ∃ x y z w : ℕ, 303 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨1, 17, 2, 3, by norm_num, by norm_num⟩
private theorem exists_304 (ho : Odd 304) :
    ∃ x y z w : ℕ, 304 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_305 (ho : Odd 305) :
    ∃ x y z w : ℕ, 305 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨0, 16, 0, 7, by norm_num, by norm_num⟩
private theorem exists_306 (ho : Odd 306) :
    ∃ x y z w : ℕ, 306 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_307 (ho : Odd 307) :
    ∃ x y z w : ℕ, 307 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨1, 16, 1, 7, by norm_num, by norm_num⟩
private theorem exists_308 (ho : Odd 308) :
    ∃ x y z w : ℕ, 308 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)
private theorem exists_309 (ho : Odd 309) :
    ∃ x y z w : ℕ, 309 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  ⟨1, 16, 4, 6, by norm_num, by norm_num⟩
private theorem exists_310 (ho : Odd 310) :
    ∃ x y z w : ℕ, 310 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime :=
  absurd ho (by decide)

private theorem block_161_185 (n : ℕ) (hlo : 161 ≤ n) (hhi : n ≤ 185) (h0 : 0 < n) (h1 : Odd n) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime := by
  interval_cases n
  · exact exists_161 h1
  · exact exists_162 h1
  · exact exists_163 h1
  · exact exists_164 h1
  · exact exists_165 h1
  · exact exists_166 h1
  · exact exists_167 h1
  · exact exists_168 h1
  · exact exists_169 h1
  · exact exists_170 h1
  · exact exists_171 h1
  · exact exists_172 h1
  · exact exists_173 h1
  · exact exists_174 h1
  · exact exists_175 h1
  · exact exists_176 h1
  · exact exists_177 h1
  · exact exists_178 h1
  · exact exists_179 h1
  · exact exists_180 h1
  · exact exists_181 h1
  · exact exists_182 h1
  · exact exists_183 h1
  · exact exists_184 h1
  · exact exists_185 h1
private theorem block_186_210 (n : ℕ) (hlo : 186 ≤ n) (hhi : n ≤ 210) (h0 : 0 < n) (h1 : Odd n) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime := by
  interval_cases n
  · exact exists_186 h1
  · exact exists_187 h1
  · exact exists_188 h1
  · exact exists_189 h1
  · exact exists_190 h1
  · exact exists_191 h1
  · exact exists_192 h1
  · exact exists_193 h1
  · exact exists_194 h1
  · exact exists_195 h1
  · exact exists_196 h1
  · exact exists_197 h1
  · exact exists_198 h1
  · exact exists_199 h1
  · exact exists_200 h1
  · exact exists_201 h1
  · exact exists_202 h1
  · exact exists_203 h1
  · exact exists_204 h1
  · exact exists_205 h1
  · exact exists_206 h1
  · exact exists_207 h1
  · exact exists_208 h1
  · exact exists_209 h1
  · exact exists_210 h1
private theorem block_211_235 (n : ℕ) (hlo : 211 ≤ n) (hhi : n ≤ 235) (h0 : 0 < n) (h1 : Odd n) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime := by
  interval_cases n
  · exact exists_211 h1
  · exact exists_212 h1
  · exact exists_213 h1
  · exact exists_214 h1
  · exact exists_215 h1
  · exact exists_216 h1
  · exact exists_217 h1
  · exact exists_218 h1
  · exact exists_219 h1
  · exact exists_220 h1
  · exact exists_221 h1
  · exact exists_222 h1
  · exact exists_223 h1
  · exact exists_224 h1
  · exact exists_225 h1
  · exact exists_226 h1
  · exact exists_227 h1
  · exact exists_228 h1
  · exact exists_229 h1
  · exact exists_230 h1
  · exact exists_231 h1
  · exact exists_232 h1
  · exact exists_233 h1
  · exact exists_234 h1
  · exact exists_235 h1
private theorem block_236_260 (n : ℕ) (hlo : 236 ≤ n) (hhi : n ≤ 260) (h0 : 0 < n) (h1 : Odd n) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime := by
  interval_cases n
  · exact exists_236 h1
  · exact exists_237 h1
  · exact exists_238 h1
  · exact exists_239 h1
  · exact exists_240 h1
  · exact exists_241 h1
  · exact exists_242 h1
  · exact exists_243 h1
  · exact exists_244 h1
  · exact exists_245 h1
  · exact exists_246 h1
  · exact exists_247 h1
  · exact exists_248 h1
  · exact exists_249 h1
  · exact exists_250 h1
  · exact exists_251 h1
  · exact exists_252 h1
  · exact exists_253 h1
  · exact exists_254 h1
  · exact exists_255 h1
  · exact exists_256 h1
  · exact exists_257 h1
  · exact exists_258 h1
  · exact exists_259 h1
  · exact exists_260 h1
private theorem block_261_285 (n : ℕ) (hlo : 261 ≤ n) (hhi : n ≤ 285) (h0 : 0 < n) (h1 : Odd n) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime := by
  interval_cases n
  · exact exists_261 h1
  · exact exists_262 h1
  · exact exists_263 h1
  · exact exists_264 h1
  · exact exists_265 h1
  · exact exists_266 h1
  · exact exists_267 h1
  · exact exists_268 h1
  · exact exists_269 h1
  · exact exists_270 h1
  · exact exists_271 h1
  · exact exists_272 h1
  · exact exists_273 h1
  · exact exists_274 h1
  · exact exists_275 h1
  · exact exists_276 h1
  · exact exists_277 h1
  · exact exists_278 h1
  · exact exists_279 h1
  · exact exists_280 h1
  · exact exists_281 h1
  · exact exists_282 h1
  · exact exists_283 h1
  · exact exists_284 h1
  · exact exists_285 h1
private theorem block_286_310 (n : ℕ) (hlo : 286 ≤ n) (hhi : n ≤ 310) (h0 : 0 < n) (h1 : Odd n) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime := by
  interval_cases n
  · exact exists_286 h1
  · exact exists_287 h1
  · exact exists_288 h1
  · exact exists_289 h1
  · exact exists_290 h1
  · exact exists_291 h1
  · exact exists_292 h1
  · exact exists_293 h1
  · exact exists_294 h1
  · exact exists_295 h1
  · exact exists_296 h1
  · exact exists_297 h1
  · exact exists_298 h1
  · exact exists_299 h1
  · exact exists_300 h1
  · exact exists_301 h1
  · exact exists_302 h1
  · exact exists_303 h1
  · exact exists_304 h1
  · exact exists_305 h1
  · exact exists_306 h1
  · exact exists_307 h1
  · exact exists_308 h1
  · exact exists_309 h1
  · exact exists_310 h1

private theorem of_range (n : ℕ) (hlo : 161 ≤ n) (hN : n ≤ 310) (h0 : 0 < n) (h1 : Odd n) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime := by
  rcases Nat.lt_or_ge n 186 with h186 | h186
  · exact block_161_185 n hlo (Nat.lt_succ_iff.mp h186) h0 h1
  rcases Nat.lt_or_ge n 211 with h211 | h211
  · exact block_186_210 n h186 (Nat.lt_succ_iff.mp h211) h0 h1
  rcases Nat.lt_or_ge n 236 with h236 | h236
  · exact block_211_235 n h211 (Nat.lt_succ_iff.mp h236) h0 h1
  rcases Nat.lt_or_ge n 261 with h261 | h261
  · exact block_236_260 n h236 (Nat.lt_succ_iff.mp h261) h0 h1
  rcases Nat.lt_or_ge n 286 with h286 | h286
  · exact block_261_285 n h261 (Nat.lt_succ_iff.mp h286) h0 h1
  exact block_286_310 n h286 hN h0 h1

def H1 : Prop := ∀ n : ℕ, 160 < n → n ≤ 310 → 0 < n → Odd n → ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime

def H2 : Prop := ∀ n : ℕ, 310 < n → 0 < n → Odd n → ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1
  have hl : 161 ≤ n := by omega
  exact of_range n hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a291191_R2_H3_R1.H2 := by
  intro h1 h2 n hlo a0 a1
  by_cases hle : n ≤ 310
  · exact h1 n hlo hle a0 a1
  · exact h2 n (by omega) a0 a1

end OMA.R_oeis_a291191_R2_H3_R1_H2_R1
