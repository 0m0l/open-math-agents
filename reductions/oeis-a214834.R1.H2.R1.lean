import OMAReductions.R_oeis_a214834_R1
import Mathlib

/-
  Every k with 200 < k ≤ 350 has i + j + 1 = k with 4i + 3 and 4j + 3 prime.
  The leftover is every k > 350.
-/

namespace OMA.R_oeis_a214834_R1_H2_R1

private theorem exists_201 : (0 < 201 → ∃ i j : ℕ, i + j + 1 = 201 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨4, 196, by norm_num, by norm_num, by norm_num⟩
private theorem exists_202 : (0 < 202 → ∃ i j : ℕ, i + j + 1 = 202 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨5, 196, by norm_num, by norm_num, by norm_num⟩
private theorem exists_203 : (0 < 203 → ∃ i j : ℕ, i + j + 1 = 203 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 202, by norm_num, by norm_num, by norm_num⟩
private theorem exists_204 : (0 < 204 → ∃ i j : ℕ, i + j + 1 = 204 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨1, 202, by norm_num, by norm_num, by norm_num⟩
private theorem exists_205 : (0 < 205 → ∃ i j : ℕ, i + j + 1 = 205 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨2, 202, by norm_num, by norm_num, by norm_num⟩
private theorem exists_206 : (0 < 206 → ∃ i j : ℕ, i + j + 1 = 206 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 205, by norm_num, by norm_num, by norm_num⟩
private theorem exists_207 : (0 < 207 → ∃ i j : ℕ, i + j + 1 = 207 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 206, by norm_num, by norm_num, by norm_num⟩
private theorem exists_208 : (0 < 208 → ∃ i j : ℕ, i + j + 1 = 208 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨1, 206, by norm_num, by norm_num, by norm_num⟩
private theorem exists_209 : (0 < 209 → ∃ i j : ℕ, i + j + 1 = 209 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨2, 206, by norm_num, by norm_num, by norm_num⟩
private theorem exists_210 : (0 < 210 → ∃ i j : ℕ, i + j + 1 = 210 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 209, by norm_num, by norm_num, by norm_num⟩
private theorem exists_211 : (0 < 211 → ∃ i j : ℕ, i + j + 1 = 211 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨1, 209, by norm_num, by norm_num, by norm_num⟩
private theorem exists_212 : (0 < 212 → ∃ i j : ℕ, i + j + 1 = 212 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨2, 209, by norm_num, by norm_num, by norm_num⟩
private theorem exists_213 : (0 < 213 → ∃ i j : ℕ, i + j + 1 = 213 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨7, 205, by norm_num, by norm_num, by norm_num⟩
private theorem exists_214 : (0 < 214 → ∃ i j : ℕ, i + j + 1 = 214 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨4, 209, by norm_num, by norm_num, by norm_num⟩
private theorem exists_215 : (0 < 215 → ∃ i j : ℕ, i + j + 1 = 215 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 214, by norm_num, by norm_num, by norm_num⟩
private theorem exists_216 : (0 < 216 → ∃ i j : ℕ, i + j + 1 = 216 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 215, by norm_num, by norm_num, by norm_num⟩
private theorem exists_217 : (0 < 217 → ∃ i j : ℕ, i + j + 1 = 217 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨1, 215, by norm_num, by norm_num, by norm_num⟩
private theorem exists_218 : (0 < 218 → ∃ i j : ℕ, i + j + 1 = 218 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨2, 215, by norm_num, by norm_num, by norm_num⟩
private theorem exists_219 : (0 < 219 → ∃ i j : ℕ, i + j + 1 = 219 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨4, 214, by norm_num, by norm_num, by norm_num⟩
private theorem exists_220 : (0 < 220 → ∃ i j : ℕ, i + j + 1 = 220 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨4, 215, by norm_num, by norm_num, by norm_num⟩
private theorem exists_221 : (0 < 221 → ∃ i j : ℕ, i + j + 1 = 221 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 220, by norm_num, by norm_num, by norm_num⟩
private theorem exists_222 : (0 < 222 → ∃ i j : ℕ, i + j + 1 = 222 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 221, by norm_num, by norm_num, by norm_num⟩
private theorem exists_223 : (0 < 223 → ∃ i j : ℕ, i + j + 1 = 223 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨1, 221, by norm_num, by norm_num, by norm_num⟩
private theorem exists_224 : (0 < 224 → ∃ i j : ℕ, i + j + 1 = 224 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨2, 221, by norm_num, by norm_num, by norm_num⟩
private theorem exists_225 : (0 < 225 → ∃ i j : ℕ, i + j + 1 = 225 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨4, 220, by norm_num, by norm_num, by norm_num⟩
private theorem exists_226 : (0 < 226 → ∃ i j : ℕ, i + j + 1 = 226 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨4, 221, by norm_num, by norm_num, by norm_num⟩
private theorem exists_227 : (0 < 227 → ∃ i j : ℕ, i + j + 1 = 227 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 226, by norm_num, by norm_num, by norm_num⟩
private theorem exists_228 : (0 < 228 → ∃ i j : ℕ, i + j + 1 = 228 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 227, by norm_num, by norm_num, by norm_num⟩
private theorem exists_229 : (0 < 229 → ∃ i j : ℕ, i + j + 1 = 229 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨1, 227, by norm_num, by norm_num, by norm_num⟩
private theorem exists_230 : (0 < 230 → ∃ i j : ℕ, i + j + 1 = 230 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 229, by norm_num, by norm_num, by norm_num⟩
private theorem exists_231 : (0 < 231 → ∃ i j : ℕ, i + j + 1 = 231 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨1, 229, by norm_num, by norm_num, by norm_num⟩
private theorem exists_232 : (0 < 232 → ∃ i j : ℕ, i + j + 1 = 232 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨2, 229, by norm_num, by norm_num, by norm_num⟩
private theorem exists_233 : (0 < 233 → ∃ i j : ℕ, i + j + 1 = 233 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨5, 227, by norm_num, by norm_num, by norm_num⟩
private theorem exists_234 : (0 < 234 → ∃ i j : ℕ, i + j + 1 = 234 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨4, 229, by norm_num, by norm_num, by norm_num⟩
private theorem exists_235 : (0 < 235 → ∃ i j : ℕ, i + j + 1 = 235 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨5, 229, by norm_num, by norm_num, by norm_num⟩
private theorem exists_236 : (0 < 236 → ∃ i j : ℕ, i + j + 1 = 236 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨14, 221, by norm_num, by norm_num, by norm_num⟩
private theorem exists_237 : (0 < 237 → ∃ i j : ℕ, i + j + 1 = 237 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 236, by norm_num, by norm_num, by norm_num⟩
private theorem exists_238 : (0 < 238 → ∃ i j : ℕ, i + j + 1 = 238 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨1, 236, by norm_num, by norm_num, by norm_num⟩
private theorem exists_239 : (0 < 239 → ∃ i j : ℕ, i + j + 1 = 239 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨2, 236, by norm_num, by norm_num, by norm_num⟩
private theorem exists_240 : (0 < 240 → ∃ i j : ℕ, i + j + 1 = 240 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨10, 229, by norm_num, by norm_num, by norm_num⟩
private theorem exists_241 : (0 < 241 → ∃ i j : ℕ, i + j + 1 = 241 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨4, 236, by norm_num, by norm_num, by norm_num⟩
private theorem exists_242 : (0 < 242 → ∃ i j : ℕ, i + j + 1 = 242 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 241, by norm_num, by norm_num, by norm_num⟩
private theorem exists_243 : (0 < 243 → ∃ i j : ℕ, i + j + 1 = 243 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 242, by norm_num, by norm_num, by norm_num⟩
private theorem exists_244 : (0 < 244 → ∃ i j : ℕ, i + j + 1 = 244 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨1, 242, by norm_num, by norm_num, by norm_num⟩
private theorem exists_245 : (0 < 245 → ∃ i j : ℕ, i + j + 1 = 245 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨2, 242, by norm_num, by norm_num, by norm_num⟩
private theorem exists_246 : (0 < 246 → ∃ i j : ℕ, i + j + 1 = 246 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 245, by norm_num, by norm_num, by norm_num⟩
private theorem exists_247 : (0 < 247 → ∃ i j : ℕ, i + j + 1 = 247 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨1, 245, by norm_num, by norm_num, by norm_num⟩
private theorem exists_248 : (0 < 248 → ∃ i j : ℕ, i + j + 1 = 248 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 247, by norm_num, by norm_num, by norm_num⟩
private theorem exists_249 : (0 < 249 → ∃ i j : ℕ, i + j + 1 = 249 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨1, 247, by norm_num, by norm_num, by norm_num⟩
private theorem exists_250 : (0 < 250 → ∃ i j : ℕ, i + j + 1 = 250 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨2, 247, by norm_num, by norm_num, by norm_num⟩
private theorem exists_251 : (0 < 251 → ∃ i j : ℕ, i + j + 1 = 251 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨5, 245, by norm_num, by norm_num, by norm_num⟩
private theorem exists_252 : (0 < 252 → ∃ i j : ℕ, i + j + 1 = 252 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨4, 247, by norm_num, by norm_num, by norm_num⟩
private theorem exists_253 : (0 < 253 → ∃ i j : ℕ, i + j + 1 = 253 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨5, 247, by norm_num, by norm_num, by norm_num⟩
private theorem exists_254 : (0 < 254 → ∃ i j : ℕ, i + j + 1 = 254 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨11, 242, by norm_num, by norm_num, by norm_num⟩
private theorem exists_255 : (0 < 255 → ∃ i j : ℕ, i + j + 1 = 255 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 254, by norm_num, by norm_num, by norm_num⟩
private theorem exists_256 : (0 < 256 → ∃ i j : ℕ, i + j + 1 = 256 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨1, 254, by norm_num, by norm_num, by norm_num⟩
private theorem exists_257 : (0 < 257 → ∃ i j : ℕ, i + j + 1 = 257 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨2, 254, by norm_num, by norm_num, by norm_num⟩
private theorem exists_258 : (0 < 258 → ∃ i j : ℕ, i + j + 1 = 258 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 257, by norm_num, by norm_num, by norm_num⟩
private theorem exists_259 : (0 < 259 → ∃ i j : ℕ, i + j + 1 = 259 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨1, 257, by norm_num, by norm_num, by norm_num⟩
private theorem exists_260 : (0 < 260 → ∃ i j : ℕ, i + j + 1 = 260 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 259, by norm_num, by norm_num, by norm_num⟩
private theorem exists_261 : (0 < 261 → ∃ i j : ℕ, i + j + 1 = 261 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨1, 259, by norm_num, by norm_num, by norm_num⟩
private theorem exists_262 : (0 < 262 → ∃ i j : ℕ, i + j + 1 = 262 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨2, 259, by norm_num, by norm_num, by norm_num⟩
private theorem exists_263 : (0 < 263 → ∃ i j : ℕ, i + j + 1 = 263 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 262, by norm_num, by norm_num, by norm_num⟩
private theorem exists_264 : (0 < 264 → ∃ i j : ℕ, i + j + 1 = 264 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨1, 262, by norm_num, by norm_num, by norm_num⟩
private theorem exists_265 : (0 < 265 → ∃ i j : ℕ, i + j + 1 = 265 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨2, 262, by norm_num, by norm_num, by norm_num⟩
private theorem exists_266 : (0 < 266 → ∃ i j : ℕ, i + j + 1 = 266 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 265, by norm_num, by norm_num, by norm_num⟩
private theorem exists_267 : (0 < 267 → ∃ i j : ℕ, i + j + 1 = 267 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨1, 265, by norm_num, by norm_num, by norm_num⟩
private theorem exists_268 : (0 < 268 → ∃ i j : ℕ, i + j + 1 = 268 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨2, 265, by norm_num, by norm_num, by norm_num⟩
private theorem exists_269 : (0 < 269 → ∃ i j : ℕ, i + j + 1 = 269 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨11, 257, by norm_num, by norm_num, by norm_num⟩
private theorem exists_270 : (0 < 270 → ∃ i j : ℕ, i + j + 1 = 270 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨4, 265, by norm_num, by norm_num, by norm_num⟩
private theorem exists_271 : (0 < 271 → ∃ i j : ℕ, i + j + 1 = 271 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨5, 265, by norm_num, by norm_num, by norm_num⟩
private theorem exists_272 : (0 < 272 → ∃ i j : ℕ, i + j + 1 = 272 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 271, by norm_num, by norm_num, by norm_num⟩
private theorem exists_273 : (0 < 273 → ∃ i j : ℕ, i + j + 1 = 273 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 272, by norm_num, by norm_num, by norm_num⟩
private theorem exists_274 : (0 < 274 → ∃ i j : ℕ, i + j + 1 = 274 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨1, 272, by norm_num, by norm_num, by norm_num⟩
private theorem exists_275 : (0 < 275 → ∃ i j : ℕ, i + j + 1 = 275 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨2, 272, by norm_num, by norm_num, by norm_num⟩
private theorem exists_276 : (0 < 276 → ∃ i j : ℕ, i + j + 1 = 276 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 275, by norm_num, by norm_num, by norm_num⟩
private theorem exists_277 : (0 < 277 → ∃ i j : ℕ, i + j + 1 = 277 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨1, 275, by norm_num, by norm_num, by norm_num⟩
private theorem exists_278 : (0 < 278 → ∃ i j : ℕ, i + j + 1 = 278 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨2, 275, by norm_num, by norm_num, by norm_num⟩
private theorem exists_279 : (0 < 279 → ∃ i j : ℕ, i + j + 1 = 279 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨7, 271, by norm_num, by norm_num, by norm_num⟩
private theorem exists_280 : (0 < 280 → ∃ i j : ℕ, i + j + 1 = 280 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨4, 275, by norm_num, by norm_num, by norm_num⟩
private theorem exists_281 : (0 < 281 → ∃ i j : ℕ, i + j + 1 = 281 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 280, by norm_num, by norm_num, by norm_num⟩
private theorem exists_282 : (0 < 282 → ∃ i j : ℕ, i + j + 1 = 282 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨1, 280, by norm_num, by norm_num, by norm_num⟩
private theorem exists_283 : (0 < 283 → ∃ i j : ℕ, i + j + 1 = 283 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨2, 280, by norm_num, by norm_num, by norm_num⟩
private theorem exists_284 : (0 < 284 → ∃ i j : ℕ, i + j + 1 = 284 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨11, 272, by norm_num, by norm_num, by norm_num⟩
private theorem exists_285 : (0 < 285 → ∃ i j : ℕ, i + j + 1 = 285 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨4, 280, by norm_num, by norm_num, by norm_num⟩
private theorem exists_286 : (0 < 286 → ∃ i j : ℕ, i + j + 1 = 286 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨5, 280, by norm_num, by norm_num, by norm_num⟩
private theorem exists_287 : (0 < 287 → ∃ i j : ℕ, i + j + 1 = 287 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨11, 275, by norm_num, by norm_num, by norm_num⟩
private theorem exists_288 : (0 < 288 → ∃ i j : ℕ, i + j + 1 = 288 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 287, by norm_num, by norm_num, by norm_num⟩
private theorem exists_289 : (0 < 289 → ∃ i j : ℕ, i + j + 1 = 289 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨1, 287, by norm_num, by norm_num, by norm_num⟩
private theorem exists_290 : (0 < 290 → ∃ i j : ℕ, i + j + 1 = 290 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨2, 287, by norm_num, by norm_num, by norm_num⟩
private theorem exists_291 : (0 < 291 → ∃ i j : ℕ, i + j + 1 = 291 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 290, by norm_num, by norm_num, by norm_num⟩
private theorem exists_292 : (0 < 292 → ∃ i j : ℕ, i + j + 1 = 292 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨1, 290, by norm_num, by norm_num, by norm_num⟩
private theorem exists_293 : (0 < 293 → ∃ i j : ℕ, i + j + 1 = 293 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 292, by norm_num, by norm_num, by norm_num⟩
private theorem exists_294 : (0 < 294 → ∃ i j : ℕ, i + j + 1 = 294 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨1, 292, by norm_num, by norm_num, by norm_num⟩
private theorem exists_295 : (0 < 295 → ∃ i j : ℕ, i + j + 1 = 295 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨2, 292, by norm_num, by norm_num, by norm_num⟩
private theorem exists_296 : (0 < 296 → ∃ i j : ℕ, i + j + 1 = 296 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨5, 290, by norm_num, by norm_num, by norm_num⟩
private theorem exists_297 : (0 < 297 → ∃ i j : ℕ, i + j + 1 = 297 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 296, by norm_num, by norm_num, by norm_num⟩
private theorem exists_298 : (0 < 298 → ∃ i j : ℕ, i + j + 1 = 298 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨1, 296, by norm_num, by norm_num, by norm_num⟩
private theorem exists_299 : (0 < 299 → ∃ i j : ℕ, i + j + 1 = 299 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨2, 296, by norm_num, by norm_num, by norm_num⟩
private theorem exists_300 : (0 < 300 → ∃ i j : ℕ, i + j + 1 = 300 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨7, 292, by norm_num, by norm_num, by norm_num⟩
private theorem exists_301 : (0 < 301 → ∃ i j : ℕ, i + j + 1 = 301 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨4, 296, by norm_num, by norm_num, by norm_num⟩
private theorem exists_302 : (0 < 302 → ∃ i j : ℕ, i + j + 1 = 302 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨5, 296, by norm_num, by norm_num, by norm_num⟩
private theorem exists_303 : (0 < 303 → ∃ i j : ℕ, i + j + 1 = 303 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨10, 292, by norm_num, by norm_num, by norm_num⟩
private theorem exists_304 : (0 < 304 → ∃ i j : ℕ, i + j + 1 = 304 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨7, 296, by norm_num, by norm_num, by norm_num⟩
private theorem exists_305 : (0 < 305 → ∃ i j : ℕ, i + j + 1 = 305 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨14, 290, by norm_num, by norm_num, by norm_num⟩
private theorem exists_306 : (0 < 306 → ∃ i j : ℕ, i + j + 1 = 306 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 305, by norm_num, by norm_num, by norm_num⟩
private theorem exists_307 : (0 < 307 → ∃ i j : ℕ, i + j + 1 = 307 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨1, 305, by norm_num, by norm_num, by norm_num⟩
private theorem exists_308 : (0 < 308 → ∃ i j : ℕ, i + j + 1 = 308 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 307, by norm_num, by norm_num, by norm_num⟩
private theorem exists_309 : (0 < 309 → ∃ i j : ℕ, i + j + 1 = 309 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨1, 307, by norm_num, by norm_num, by norm_num⟩
private theorem exists_310 : (0 < 310 → ∃ i j : ℕ, i + j + 1 = 310 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨2, 307, by norm_num, by norm_num, by norm_num⟩
private theorem exists_311 : (0 < 311 → ∃ i j : ℕ, i + j + 1 = 311 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨5, 305, by norm_num, by norm_num, by norm_num⟩
private theorem exists_312 : (0 < 312 → ∃ i j : ℕ, i + j + 1 = 312 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨4, 307, by norm_num, by norm_num, by norm_num⟩
private theorem exists_313 : (0 < 313 → ∃ i j : ℕ, i + j + 1 = 313 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨5, 307, by norm_num, by norm_num, by norm_num⟩
private theorem exists_314 : (0 < 314 → ∃ i j : ℕ, i + j + 1 = 314 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨17, 296, by norm_num, by norm_num, by norm_num⟩
private theorem exists_315 : (0 < 315 → ∃ i j : ℕ, i + j + 1 = 315 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 314, by norm_num, by norm_num, by norm_num⟩
private theorem exists_316 : (0 < 316 → ∃ i j : ℕ, i + j + 1 = 316 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨1, 314, by norm_num, by norm_num, by norm_num⟩
private theorem exists_317 : (0 < 317 → ∃ i j : ℕ, i + j + 1 = 317 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨2, 314, by norm_num, by norm_num, by norm_num⟩
private theorem exists_318 : (0 < 318 → ∃ i j : ℕ, i + j + 1 = 318 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨10, 307, by norm_num, by norm_num, by norm_num⟩
private theorem exists_319 : (0 < 319 → ∃ i j : ℕ, i + j + 1 = 319 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨4, 314, by norm_num, by norm_num, by norm_num⟩
private theorem exists_320 : (0 < 320 → ∃ i j : ℕ, i + j + 1 = 320 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 319, by norm_num, by norm_num, by norm_num⟩
private theorem exists_321 : (0 < 321 → ∃ i j : ℕ, i + j + 1 = 321 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 320, by norm_num, by norm_num, by norm_num⟩
private theorem exists_322 : (0 < 322 → ∃ i j : ℕ, i + j + 1 = 322 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨1, 320, by norm_num, by norm_num, by norm_num⟩
private theorem exists_323 : (0 < 323 → ∃ i j : ℕ, i + j + 1 = 323 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 322, by norm_num, by norm_num, by norm_num⟩
private theorem exists_324 : (0 < 324 → ∃ i j : ℕ, i + j + 1 = 324 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨1, 322, by norm_num, by norm_num, by norm_num⟩
private theorem exists_325 : (0 < 325 → ∃ i j : ℕ, i + j + 1 = 325 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨2, 322, by norm_num, by norm_num, by norm_num⟩
private theorem exists_326 : (0 < 326 → ∃ i j : ℕ, i + j + 1 = 326 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 325, by norm_num, by norm_num, by norm_num⟩
private theorem exists_327 : (0 < 327 → ∃ i j : ℕ, i + j + 1 = 327 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 326, by norm_num, by norm_num, by norm_num⟩
private theorem exists_328 : (0 < 328 → ∃ i j : ℕ, i + j + 1 = 328 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨1, 326, by norm_num, by norm_num, by norm_num⟩
private theorem exists_329 : (0 < 329 → ∃ i j : ℕ, i + j + 1 = 329 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨2, 326, by norm_num, by norm_num, by norm_num⟩
private theorem exists_330 : (0 < 330 → ∃ i j : ℕ, i + j + 1 = 330 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 329, by norm_num, by norm_num, by norm_num⟩
private theorem exists_331 : (0 < 331 → ∃ i j : ℕ, i + j + 1 = 331 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨1, 329, by norm_num, by norm_num, by norm_num⟩
private theorem exists_332 : (0 < 332 → ∃ i j : ℕ, i + j + 1 = 332 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 331, by norm_num, by norm_num, by norm_num⟩
private theorem exists_333 : (0 < 333 → ∃ i j : ℕ, i + j + 1 = 333 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨1, 331, by norm_num, by norm_num, by norm_num⟩
private theorem exists_334 : (0 < 334 → ∃ i j : ℕ, i + j + 1 = 334 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨2, 331, by norm_num, by norm_num, by norm_num⟩
private theorem exists_335 : (0 < 335 → ∃ i j : ℕ, i + j + 1 = 335 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨5, 329, by norm_num, by norm_num, by norm_num⟩
private theorem exists_336 : (0 < 336 → ∃ i j : ℕ, i + j + 1 = 336 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨4, 331, by norm_num, by norm_num, by norm_num⟩
private theorem exists_337 : (0 < 337 → ∃ i j : ℕ, i + j + 1 = 337 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨5, 331, by norm_num, by norm_num, by norm_num⟩
private theorem exists_338 : (0 < 338 → ∃ i j : ℕ, i + j + 1 = 338 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨11, 326, by norm_num, by norm_num, by norm_num⟩
private theorem exists_339 : (0 < 339 → ∃ i j : ℕ, i + j + 1 = 339 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨7, 331, by norm_num, by norm_num, by norm_num⟩
private theorem exists_340 : (0 < 340 → ∃ i j : ℕ, i + j + 1 = 340 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨10, 329, by norm_num, by norm_num, by norm_num⟩
private theorem exists_341 : (0 < 341 → ∃ i j : ℕ, i + j + 1 = 341 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨11, 329, by norm_num, by norm_num, by norm_num⟩
private theorem exists_342 : (0 < 342 → ∃ i j : ℕ, i + j + 1 = 342 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 341, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343 : (0 < 343 → ∃ i j : ℕ, i + j + 1 = 343 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨1, 341, by norm_num, by norm_num, by norm_num⟩
private theorem exists_344 : (0 < 344 → ∃ i j : ℕ, i + j + 1 = 344 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨2, 341, by norm_num, by norm_num, by norm_num⟩
private theorem exists_345 : (0 < 345 → ∃ i j : ℕ, i + j + 1 = 345 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨19, 325, by norm_num, by norm_num, by norm_num⟩
private theorem exists_346 : (0 < 346 → ∃ i j : ℕ, i + j + 1 = 346 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨4, 341, by norm_num, by norm_num, by norm_num⟩
private theorem exists_347 : (0 < 347 → ∃ i j : ℕ, i + j + 1 = 347 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨5, 341, by norm_num, by norm_num, by norm_num⟩
private theorem exists_348 : (0 < 348 → ∃ i j : ℕ, i + j + 1 = 348 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨16, 331, by norm_num, by norm_num, by norm_num⟩
private theorem exists_349 : (0 < 349 → ∃ i j : ℕ, i + j + 1 = 349 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨7, 341, by norm_num, by norm_num, by norm_num⟩
private theorem exists_350 : (0 < 350 → ∃ i j : ℕ, i + j + 1 = 350 ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) :=
  fun _ => ⟨0, 349, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_201_220 (k : ℕ) (hlo : 201 ≤ k) (hhi : k ≤ 220) :
    (0 < k → ∃ i j : ℕ, i + j + 1 = k ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) := by
  interval_cases k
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
private theorem exists_block_221_240 (k : ℕ) (hlo : 221 ≤ k) (hhi : k ≤ 240) :
    (0 < k → ∃ i j : ℕ, i + j + 1 = k ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) := by
  interval_cases k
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
private theorem exists_block_241_260 (k : ℕ) (hlo : 241 ≤ k) (hhi : k ≤ 260) :
    (0 < k → ∃ i j : ℕ, i + j + 1 = k ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) := by
  interval_cases k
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
private theorem exists_block_261_280 (k : ℕ) (hlo : 261 ≤ k) (hhi : k ≤ 280) :
    (0 < k → ∃ i j : ℕ, i + j + 1 = k ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) := by
  interval_cases k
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
private theorem exists_block_281_300 (k : ℕ) (hlo : 281 ≤ k) (hhi : k ≤ 300) :
    (0 < k → ∃ i j : ℕ, i + j + 1 = k ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) := by
  interval_cases k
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
private theorem exists_block_301_320 (k : ℕ) (hlo : 301 ≤ k) (hhi : k ≤ 320) :
    (0 < k → ∃ i j : ℕ, i + j + 1 = k ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) := by
  interval_cases k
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
private theorem exists_block_321_340 (k : ℕ) (hlo : 321 ≤ k) (hhi : k ≤ 340) :
    (0 < k → ∃ i j : ℕ, i + j + 1 = k ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) := by
  interval_cases k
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
private theorem exists_block_341_350 (k : ℕ) (hlo : 341 ≤ k) (hhi : k ≤ 350) :
    (0 < k → ∃ i j : ℕ, i + j + 1 = k ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) := by
  interval_cases k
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

private theorem exists_of_range (k : ℕ) (hn : 200 < k) (hN : k ≤ 350) :
    (0 < k → ∃ i j : ℕ, i + j + 1 = k ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime) := by
  rcases Nat.lt_or_ge k 221 with h221 | h221
  · exact exists_block_201_220 k (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h221)
  rcases Nat.lt_or_ge k 241 with h241 | h241
  · exact exists_block_221_240 k h221 (Nat.lt_succ_iff.mp h241)
  rcases Nat.lt_or_ge k 261 with h261 | h261
  · exact exists_block_241_260 k h241 (Nat.lt_succ_iff.mp h261)
  rcases Nat.lt_or_ge k 281 with h281 | h281
  · exact exists_block_261_280 k h261 (Nat.lt_succ_iff.mp h281)
  rcases Nat.lt_or_ge k 301 with h301 | h301
  · exact exists_block_281_300 k h281 (Nat.lt_succ_iff.mp h301)
  rcases Nat.lt_or_ge k 321 with h321 | h321
  · exact exists_block_301_320 k h301 (Nat.lt_succ_iff.mp h321)
  rcases Nat.lt_or_ge k 341 with h341 | h341
  · exact exists_block_321_340 k h321 (Nat.lt_succ_iff.mp h341)
  exact exists_block_341_350 k h341 hN

def H1 : Prop :=
  ∀ k : ℕ, 200 < k → k ≤ 350 → (0 < k → ∃ i j : ℕ, i + j + 1 = k ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime)

def H2 : Prop :=
  ∀ k : ℕ, 350 < k → (0 < k → ∃ i j : ℕ, i + j + 1 = k ∧ (4 * i + 3).Prime ∧ (4 * j + 3).Prime)

theorem H1_holds : H1 := by
  intro k hn hN
  exact exists_of_range k hn hN

theorem main : H1 → H2 → OMA.R_oeis_a214834_R1.H2 := by
  intro h1 h2 k hk
  rcases Nat.lt_or_ge 350 k with h | h
  · exact h2 k h
  · exact h1 k hk h

end OMA.R_oeis_a214834_R1_H2_R1
