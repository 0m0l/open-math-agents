import OMAReductions.R_oeis_a343974_R1_H2_R1_H1_R1
import Mathlib

/-
  Every n with 201 ≤ n ≤ 350: n = a + b with 6a + 5, 6a + 7, 6b + 7 prime.
  The leftover is every n > 350.
-/

namespace OMA.R_oeis_a343974_R1_H2_R1_H1_R1_H2_R1

private theorem exists_201 : ∃ a b : ℕ, a + b = 201 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨0, 201, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_202 : ∃ a b : ℕ, a + b = 202 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨1, 201, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_203 : ∃ a b : ℕ, a + b = 203 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨2, 201, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_204 : ∃ a b : ℕ, a + b = 204 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨0, 204, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_205 : ∃ a b : ℕ, a + b = 205 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨0, 205, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_206 : ∃ a b : ℕ, a + b = 206 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨1, 205, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_207 : ∃ a b : ℕ, a + b = 207 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨0, 207, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_208 : ∃ a b : ℕ, a + b = 208 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨1, 207, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_209 : ∃ a b : ℕ, a + b = 209 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨2, 207, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_210 : ∃ a b : ℕ, a + b = 210 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨6, 204, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_211 : ∃ a b : ℕ, a + b = 211 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨4, 207, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_212 : ∃ a b : ℕ, a + b = 212 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨0, 212, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_213 : ∃ a b : ℕ, a + b = 213 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨1, 212, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_214 : ∃ a b : ℕ, a + b = 214 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨0, 214, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_215 : ∃ a b : ℕ, a + b = 215 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨0, 215, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_216 : ∃ a b : ℕ, a + b = 216 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨0, 216, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_217 : ∃ a b : ℕ, a + b = 217 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨1, 216, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_218 : ∃ a b : ℕ, a + b = 218 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨2, 216, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_219 : ∃ a b : ℕ, a + b = 219 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨0, 219, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_220 : ∃ a b : ℕ, a + b = 220 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨0, 220, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_221 : ∃ a b : ℕ, a + b = 221 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨1, 220, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_222 : ∃ a b : ℕ, a + b = 222 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨2, 220, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_223 : ∃ a b : ℕ, a + b = 223 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨4, 219, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_224 : ∃ a b : ℕ, a + b = 224 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨4, 220, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_225 : ∃ a b : ℕ, a + b = 225 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨6, 219, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_226 : ∃ a b : ℕ, a + b = 226 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨6, 220, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_227 : ∃ a b : ℕ, a + b = 227 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨11, 216, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_228 : ∃ a b : ℕ, a + b = 228 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨9, 219, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_229 : ∃ a b : ℕ, a + b = 229 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨0, 229, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_230 : ∃ a b : ℕ, a + b = 230 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨1, 229, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_231 : ∃ a b : ℕ, a + b = 231 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨2, 229, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_232 : ∃ a b : ℕ, a + b = 232 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨0, 232, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_233 : ∃ a b : ℕ, a + b = 233 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨1, 232, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_234 : ∃ a b : ℕ, a + b = 234 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨2, 232, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_235 : ∃ a b : ℕ, a + b = 235 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨6, 229, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_236 : ∃ a b : ℕ, a + b = 236 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨0, 236, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_237 : ∃ a b : ℕ, a + b = 237 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨0, 237, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_238 : ∃ a b : ℕ, a + b = 238 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨1, 237, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_239 : ∃ a b : ℕ, a + b = 239 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨2, 237, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_240 : ∃ a b : ℕ, a + b = 240 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨0, 240, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_241 : ∃ a b : ℕ, a + b = 241 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨0, 241, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_242 : ∃ a b : ℕ, a + b = 242 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨0, 242, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_243 : ∃ a b : ℕ, a + b = 243 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨1, 242, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_244 : ∃ a b : ℕ, a + b = 244 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨0, 244, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_245 : ∃ a b : ℕ, a + b = 245 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨1, 244, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_246 : ∃ a b : ℕ, a + b = 246 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨0, 246, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_247 : ∃ a b : ℕ, a + b = 247 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨0, 247, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_248 : ∃ a b : ℕ, a + b = 248 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨1, 247, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_249 : ∃ a b : ℕ, a + b = 249 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨2, 247, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_250 : ∃ a b : ℕ, a + b = 250 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨4, 246, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_251 : ∃ a b : ℕ, a + b = 251 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨4, 247, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_252 : ∃ a b : ℕ, a + b = 252 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨6, 246, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_253 : ∃ a b : ℕ, a + b = 253 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨6, 247, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_254 : ∃ a b : ℕ, a + b = 254 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨0, 254, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_255 : ∃ a b : ℕ, a + b = 255 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨1, 254, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_256 : ∃ a b : ℕ, a + b = 256 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨0, 256, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_257 : ∃ a b : ℕ, a + b = 257 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨0, 257, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_258 : ∃ a b : ℕ, a + b = 258 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨1, 257, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_259 : ∃ a b : ℕ, a + b = 259 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨2, 257, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_260 : ∃ a b : ℕ, a + b = 260 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨0, 260, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_261 : ∃ a b : ℕ, a + b = 261 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨1, 260, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_262 : ∃ a b : ℕ, a + b = 262 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨0, 262, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_263 : ∃ a b : ℕ, a + b = 263 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨1, 262, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_264 : ∃ a b : ℕ, a + b = 264 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨2, 262, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_265 : ∃ a b : ℕ, a + b = 265 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨0, 265, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_266 : ∃ a b : ℕ, a + b = 266 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨1, 265, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_267 : ∃ a b : ℕ, a + b = 267 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨0, 267, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_268 : ∃ a b : ℕ, a + b = 268 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨1, 267, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_269 : ∃ a b : ℕ, a + b = 269 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨0, 269, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_270 : ∃ a b : ℕ, a + b = 270 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨0, 270, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_271 : ∃ a b : ℕ, a + b = 271 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨1, 270, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_272 : ∃ a b : ℕ, a + b = 272 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨2, 270, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_273 : ∃ a b : ℕ, a + b = 273 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨4, 269, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_274 : ∃ a b : ℕ, a + b = 274 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨4, 270, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_275 : ∃ a b : ℕ, a + b = 275 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨0, 275, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_276 : ∃ a b : ℕ, a + b = 276 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨0, 276, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_277 : ∃ a b : ℕ, a + b = 277 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨0, 277, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_278 : ∃ a b : ℕ, a + b = 278 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨1, 277, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_279 : ∃ a b : ℕ, a + b = 279 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨2, 277, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_280 : ∃ a b : ℕ, a + b = 280 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨4, 276, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_281 : ∃ a b : ℕ, a + b = 281 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨0, 281, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_282 : ∃ a b : ℕ, a + b = 282 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨0, 282, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_283 : ∃ a b : ℕ, a + b = 283 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨1, 282, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_284 : ∃ a b : ℕ, a + b = 284 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨2, 282, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_285 : ∃ a b : ℕ, a + b = 285 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨4, 281, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_286 : ∃ a b : ℕ, a + b = 286 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨0, 286, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_287 : ∃ a b : ℕ, a + b = 287 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨1, 286, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_288 : ∃ a b : ℕ, a + b = 288 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨2, 286, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_289 : ∃ a b : ℕ, a + b = 289 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨0, 289, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_290 : ∃ a b : ℕ, a + b = 290 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨0, 290, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_291 : ∃ a b : ℕ, a + b = 291 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨0, 291, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_292 : ∃ a b : ℕ, a + b = 292 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨0, 292, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_293 : ∃ a b : ℕ, a + b = 293 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨1, 292, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_294 : ∃ a b : ℕ, a + b = 294 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨2, 292, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_295 : ∃ a b : ℕ, a + b = 295 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨0, 295, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_296 : ∃ a b : ℕ, a + b = 296 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨0, 296, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_297 : ∃ a b : ℕ, a + b = 297 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨0, 297, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_298 : ∃ a b : ℕ, a + b = 298 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨1, 297, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_299 : ∃ a b : ℕ, a + b = 299 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨0, 299, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_300 : ∃ a b : ℕ, a + b = 300 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨1, 299, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_301 : ∃ a b : ℕ, a + b = 301 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨2, 299, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_302 : ∃ a b : ℕ, a + b = 302 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨6, 296, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_303 : ∃ a b : ℕ, a + b = 303 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨4, 299, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_304 : ∃ a b : ℕ, a + b = 304 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨0, 304, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_305 : ∃ a b : ℕ, a + b = 305 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨1, 304, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_306 : ∃ a b : ℕ, a + b = 306 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨2, 304, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_307 : ∃ a b : ℕ, a + b = 307 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨11, 296, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_308 : ∃ a b : ℕ, a + b = 308 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨4, 304, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_309 : ∃ a b : ℕ, a + b = 309 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨0, 309, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_310 : ∃ a b : ℕ, a + b = 310 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨0, 310, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_311 : ∃ a b : ℕ, a + b = 311 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨0, 311, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_312 : ∃ a b : ℕ, a + b = 312 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨0, 312, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_313 : ∃ a b : ℕ, a + b = 313 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨1, 312, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_314 : ∃ a b : ℕ, a + b = 314 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨2, 312, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_315 : ∃ a b : ℕ, a + b = 315 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨4, 311, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_316 : ∃ a b : ℕ, a + b = 316 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨4, 312, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_317 : ∃ a b : ℕ, a + b = 317 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨6, 311, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_318 : ∃ a b : ℕ, a + b = 318 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨6, 312, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_319 : ∃ a b : ℕ, a + b = 319 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨9, 310, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_320 : ∃ a b : ℕ, a + b = 320 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨9, 311, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_321 : ∃ a b : ℕ, a + b = 321 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨0, 321, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_322 : ∃ a b : ℕ, a + b = 322 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨1, 321, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_323 : ∃ a b : ℕ, a + b = 323 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨2, 321, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_324 : ∃ a b : ℕ, a + b = 324 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨0, 324, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_325 : ∃ a b : ℕ, a + b = 325 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨1, 324, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_326 : ∃ a b : ℕ, a + b = 326 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨2, 324, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_327 : ∃ a b : ℕ, a + b = 327 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨6, 321, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_328 : ∃ a b : ℕ, a + b = 328 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨4, 324, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_329 : ∃ a b : ℕ, a + b = 329 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨17, 312, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_330 : ∃ a b : ℕ, a + b = 330 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨0, 330, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_331 : ∃ a b : ℕ, a + b = 331 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨0, 331, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_332 : ∃ a b : ℕ, a + b = 332 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨0, 332, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_333 : ∃ a b : ℕ, a + b = 333 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨1, 332, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_334 : ∃ a b : ℕ, a + b = 334 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨0, 334, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_335 : ∃ a b : ℕ, a + b = 335 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨0, 335, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_336 : ∃ a b : ℕ, a + b = 336 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨1, 335, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_337 : ∃ a b : ℕ, a + b = 337 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨0, 337, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_338 : ∃ a b : ℕ, a + b = 338 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨1, 337, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_339 : ∃ a b : ℕ, a + b = 339 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨2, 337, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_340 : ∃ a b : ℕ, a + b = 340 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨6, 334, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_341 : ∃ a b : ℕ, a + b = 341 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨0, 341, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_342 : ∃ a b : ℕ, a + b = 342 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨1, 341, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343 : ∃ a b : ℕ, a + b = 343 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨2, 341, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_344 : ∃ a b : ℕ, a + b = 344 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨9, 335, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_345 : ∃ a b : ℕ, a + b = 345 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨4, 341, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_346 : ∃ a b : ℕ, a + b = 346 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨0, 346, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_347 : ∃ a b : ℕ, a + b = 347 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨0, 347, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_348 : ∃ a b : ℕ, a + b = 348 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨1, 347, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_349 : ∃ a b : ℕ, a + b = 349 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨2, 347, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_350 : ∃ a b : ℕ, a + b = 350 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime :=
  ⟨4, 346, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_201_220 (n : ℕ) (hlo : 201 ≤ n) (hhi : n ≤ 220) :
    ∃ a b : ℕ, a + b = n ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  interval_cases n
  · exact exists_201
  · exact exists_202
  · exact exists_203
  · exact exists_204
  · exact exists_205
  · exact exists_206
  · exact exists_207
  · exact exists_208
  · exact exists_209
  · exact exists_210
  · exact exists_211
  · exact exists_212
  · exact exists_213
  · exact exists_214
  · exact exists_215
  · exact exists_216
  · exact exists_217
  · exact exists_218
  · exact exists_219
  · exact exists_220
private theorem exists_block_221_240 (n : ℕ) (hlo : 221 ≤ n) (hhi : n ≤ 240) :
    ∃ a b : ℕ, a + b = n ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  interval_cases n
  · exact exists_221
  · exact exists_222
  · exact exists_223
  · exact exists_224
  · exact exists_225
  · exact exists_226
  · exact exists_227
  · exact exists_228
  · exact exists_229
  · exact exists_230
  · exact exists_231
  · exact exists_232
  · exact exists_233
  · exact exists_234
  · exact exists_235
  · exact exists_236
  · exact exists_237
  · exact exists_238
  · exact exists_239
  · exact exists_240
private theorem exists_block_241_260 (n : ℕ) (hlo : 241 ≤ n) (hhi : n ≤ 260) :
    ∃ a b : ℕ, a + b = n ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  interval_cases n
  · exact exists_241
  · exact exists_242
  · exact exists_243
  · exact exists_244
  · exact exists_245
  · exact exists_246
  · exact exists_247
  · exact exists_248
  · exact exists_249
  · exact exists_250
  · exact exists_251
  · exact exists_252
  · exact exists_253
  · exact exists_254
  · exact exists_255
  · exact exists_256
  · exact exists_257
  · exact exists_258
  · exact exists_259
  · exact exists_260
private theorem exists_block_261_280 (n : ℕ) (hlo : 261 ≤ n) (hhi : n ≤ 280) :
    ∃ a b : ℕ, a + b = n ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  interval_cases n
  · exact exists_261
  · exact exists_262
  · exact exists_263
  · exact exists_264
  · exact exists_265
  · exact exists_266
  · exact exists_267
  · exact exists_268
  · exact exists_269
  · exact exists_270
  · exact exists_271
  · exact exists_272
  · exact exists_273
  · exact exists_274
  · exact exists_275
  · exact exists_276
  · exact exists_277
  · exact exists_278
  · exact exists_279
  · exact exists_280
private theorem exists_block_281_300 (n : ℕ) (hlo : 281 ≤ n) (hhi : n ≤ 300) :
    ∃ a b : ℕ, a + b = n ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  interval_cases n
  · exact exists_281
  · exact exists_282
  · exact exists_283
  · exact exists_284
  · exact exists_285
  · exact exists_286
  · exact exists_287
  · exact exists_288
  · exact exists_289
  · exact exists_290
  · exact exists_291
  · exact exists_292
  · exact exists_293
  · exact exists_294
  · exact exists_295
  · exact exists_296
  · exact exists_297
  · exact exists_298
  · exact exists_299
  · exact exists_300
private theorem exists_block_301_320 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 320) :
    ∃ a b : ℕ, a + b = n ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  interval_cases n
  · exact exists_301
  · exact exists_302
  · exact exists_303
  · exact exists_304
  · exact exists_305
  · exact exists_306
  · exact exists_307
  · exact exists_308
  · exact exists_309
  · exact exists_310
  · exact exists_311
  · exact exists_312
  · exact exists_313
  · exact exists_314
  · exact exists_315
  · exact exists_316
  · exact exists_317
  · exact exists_318
  · exact exists_319
  · exact exists_320
private theorem exists_block_321_340 (n : ℕ) (hlo : 321 ≤ n) (hhi : n ≤ 340) :
    ∃ a b : ℕ, a + b = n ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  interval_cases n
  · exact exists_321
  · exact exists_322
  · exact exists_323
  · exact exists_324
  · exact exists_325
  · exact exists_326
  · exact exists_327
  · exact exists_328
  · exact exists_329
  · exact exists_330
  · exact exists_331
  · exact exists_332
  · exact exists_333
  · exact exists_334
  · exact exists_335
  · exact exists_336
  · exact exists_337
  · exact exists_338
  · exact exists_339
  · exact exists_340
private theorem exists_block_341_350 (n : ℕ) (hlo : 341 ≤ n) (hhi : n ≤ 350) :
    ∃ a b : ℕ, a + b = n ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  interval_cases n
  · exact exists_341
  · exact exists_342
  · exact exists_343
  · exact exists_344
  · exact exists_345
  · exact exists_346
  · exact exists_347
  · exact exists_348
  · exact exists_349
  · exact exists_350

private theorem exists_of_range (n : ℕ) (hn : 200 < n) (hN : n ≤ 350) :
    ∃ a b : ℕ, a + b = n ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime := by
  rcases Nat.lt_or_ge n 221 with h221 | h221
  · exact exists_block_201_220 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h221)
  rcases Nat.lt_or_ge n 241 with h241 | h241
  · exact exists_block_221_240 n h221 (Nat.lt_succ_iff.mp h241)
  rcases Nat.lt_or_ge n 261 with h261 | h261
  · exact exists_block_241_260 n h241 (Nat.lt_succ_iff.mp h261)
  rcases Nat.lt_or_ge n 281 with h281 | h281
  · exact exists_block_261_280 n h261 (Nat.lt_succ_iff.mp h281)
  rcases Nat.lt_or_ge n 301 with h301 | h301
  · exact exists_block_281_300 n h281 (Nat.lt_succ_iff.mp h301)
  rcases Nat.lt_or_ge n 321 with h321 | h321
  · exact exists_block_301_320 n h301 (Nat.lt_succ_iff.mp h321)
  rcases Nat.lt_or_ge n 341 with h341 | h341
  · exact exists_block_321_340 n h321 (Nat.lt_succ_iff.mp h341)
  exact exists_block_341_350 n h341 hN

def H1 : Prop :=
  ∀ n : ℕ, 200 < n → n ≤ 350 → ∃ a b : ℕ, a + b = n ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime

def H2 : Prop :=
  ∀ n : ℕ, 350 < n → ∃ a b : ℕ, a + b = n ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 7).Prime

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a343974_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 n hl
  rcases Nat.lt_or_ge 350 n with h | h
  · exact h2 n h
  · exact h1 n hl h

end OMA.R_oeis_a343974_R1_H2_R1_H1_R1_H2_R1
