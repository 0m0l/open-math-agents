import OMAReductions.R_oeis_a132399_R2
import Mathlib

/-
  Every even n with 216 < n ≤ 516 is zero or a prime plus a triangular number.
  The leftover is every even n > 516.
-/

namespace OMA.R_oeis_a132399_R2_H1_R1

open OMA.S_oeis_a132399

private theorem exists_217 (he : Even 217) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 217 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_218 (_ : Even 218) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 218 :=
  ⟨197, 6, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_219 (he : Even 219) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 219 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_220 (_ : Even 220) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 220 :=
  ⟨199, 6, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_221 (he : Even 221) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 221 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_222 (_ : Even 222) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 222 :=
  ⟨167, 10, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_223 (he : Even 223) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 223 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_224 (_ : Even 224) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 224 :=
  ⟨223, 1, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_225 (he : Even 225) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 225 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_226 (_ : Even 226) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 226 :=
  ⟨223, 2, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_227 (he : Even 227) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 227 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_228 (_ : Even 228) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 228 :=
  ⟨227, 1, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_229 (he : Even 229) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 229 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_230 (_ : Even 230) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 230 :=
  ⟨229, 1, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_231 (he : Even 231) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 231 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_232 (_ : Even 232) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 232 :=
  ⟨229, 2, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_233 (he : Even 233) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 233 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_234 (_ : Even 234) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 234 :=
  ⟨233, 1, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_235 (he : Even 235) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 235 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_236 (_ : Even 236) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 236 :=
  ⟨233, 2, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_237 (he : Even 237) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 237 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_238 (_ : Even 238) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 238 :=
  ⟨223, 5, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_239 (he : Even 239) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 239 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_240 (_ : Even 240) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 240 :=
  ⟨239, 1, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_241 (he : Even 241) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 241 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_242 (_ : Even 242) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 242 :=
  ⟨241, 1, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_243 (he : Even 243) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 243 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_244 (_ : Even 244) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 244 :=
  ⟨241, 2, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_245 (he : Even 245) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 245 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_246 (_ : Even 246) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 246 :=
  ⟨191, 10, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_247 (he : Even 247) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 247 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_248 (_ : Even 248) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 248 :=
  ⟨233, 5, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_249 (he : Even 249) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 249 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_250 (_ : Even 250) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 250 :=
  ⟨229, 6, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_251 (he : Even 251) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 251 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_252 (_ : Even 252) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 252 :=
  ⟨251, 1, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_253 (he : Even 253) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 253 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_254 (_ : Even 254) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 254 :=
  ⟨251, 2, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_255 (he : Even 255) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 255 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_256 (_ : Even 256) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 256 :=
  ⟨241, 5, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_257 (he : Even 257) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 257 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_258 (_ : Even 258) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 258 :=
  ⟨257, 1, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_259 (he : Even 259) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 259 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_260 (_ : Even 260) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 260 :=
  ⟨257, 2, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_261 (he : Even 261) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 261 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_262 (_ : Even 262) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 262 :=
  ⟨241, 6, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_263 (he : Even 263) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 263 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_264 (_ : Even 264) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 264 :=
  ⟨263, 1, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_265 (he : Even 265) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 265 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_266 (_ : Even 266) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 266 :=
  ⟨263, 2, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_267 (he : Even 267) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 267 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_268 (_ : Even 268) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 268 :=
  ⟨223, 9, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_269 (he : Even 269) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 269 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_270 (_ : Even 270) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 270 :=
  ⟨269, 1, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_271 (he : Even 271) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 271 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_272 (_ : Even 272) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 272 :=
  ⟨271, 1, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_273 (he : Even 273) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 273 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_274 (_ : Even 274) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 274 :=
  ⟨271, 2, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_275 (he : Even 275) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 275 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_276 (_ : Even 276) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 276 :=
  ⟨23, 22, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_277 (he : Even 277) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 277 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_278 (_ : Even 278) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 278 :=
  ⟨277, 1, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_279 (he : Even 279) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 279 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_280 (_ : Even 280) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 280 :=
  ⟨277, 2, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_281 (he : Even 281) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 281 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_282 (_ : Even 282) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 282 :=
  ⟨281, 1, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_283 (he : Even 283) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 283 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_284 (_ : Even 284) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 284 :=
  ⟨283, 1, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_285 (he : Even 285) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 285 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_286 (_ : Even 286) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 286 :=
  ⟨283, 2, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_287 (he : Even 287) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 287 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_288 (_ : Even 288) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 288 :=
  ⟨233, 10, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_289 (he : Even 289) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 289 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_290 (_ : Even 290) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 290 :=
  ⟨269, 6, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_291 (he : Even 291) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 291 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_292 (_ : Even 292) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 292 :=
  ⟨277, 5, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_293 (he : Even 293) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 293 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_294 (_ : Even 294) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 294 :=
  ⟨293, 1, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_295 (he : Even 295) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 295 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_296 (_ : Even 296) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 296 :=
  ⟨293, 2, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_297 (he : Even 297) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 297 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_298 (_ : Even 298) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 298 :=
  ⟨283, 5, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_299 (he : Even 299) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 299 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_300 (_ : Even 300) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 300 :=
  ⟨47, 22, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_301 (he : Even 301) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 301 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_302 (_ : Even 302) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 302 :=
  ⟨281, 6, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_303 (he : Even 303) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 303 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_304 (_ : Even 304) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 304 :=
  ⟨283, 6, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_305 (he : Even 305) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 305 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_306 (_ : Even 306) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 306 :=
  ⟨251, 10, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_307 (he : Even 307) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 307 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_308 (_ : Even 308) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 308 :=
  ⟨307, 1, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_309 (he : Even 309) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 309 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_310 (_ : Even 310) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 310 :=
  ⟨307, 2, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_311 (he : Even 311) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 311 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_312 (_ : Even 312) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 312 :=
  ⟨311, 1, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_313 (he : Even 313) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 313 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_314 (_ : Even 314) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 314 :=
  ⟨313, 1, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_315 (he : Even 315) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 315 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_316 (_ : Even 316) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 316 :=
  ⟨313, 2, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_317 (he : Even 317) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 317 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_318 (_ : Even 318) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 318 :=
  ⟨317, 1, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_319 (he : Even 319) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 319 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_320 (_ : Even 320) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 320 :=
  ⟨317, 2, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_321 (he : Even 321) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 321 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_322 (_ : Even 322) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 322 :=
  ⟨307, 5, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_323 (he : Even 323) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 323 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_324 (_ : Even 324) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 324 :=
  ⟨269, 10, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_325 (he : Even 325) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 325 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_326 (_ : Even 326) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 326 :=
  ⟨311, 5, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_327 (he : Even 327) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 327 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_328 (_ : Even 328) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 328 :=
  ⟨313, 5, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_329 (he : Even 329) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 329 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_330 (_ : Even 330) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 330 :=
  ⟨239, 13, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_331 (he : Even 331) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 331 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_332 (_ : Even 332) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 332 :=
  ⟨331, 1, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_333 (he : Even 333) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 333 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_334 (_ : Even 334) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 334 :=
  ⟨331, 2, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_335 (he : Even 335) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 335 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_336 (_ : Even 336) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 336 :=
  ⟨281, 10, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_337 (he : Even 337) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 337 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_338 (_ : Even 338) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 338 :=
  ⟨337, 1, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_339 (he : Even 339) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 339 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_340 (_ : Even 340) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 340 :=
  ⟨337, 2, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_341 (he : Even 341) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 341 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_342 (_ : Even 342) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 342 :=
  ⟨251, 13, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_343 (he : Even 343) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 343 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_344 (_ : Even 344) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 344 :=
  ⟨239, 14, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_345 (he : Even 345) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 345 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_346 (_ : Even 346) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 346 :=
  ⟨331, 5, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_347 (he : Even 347) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 347 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_348 (_ : Even 348) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 348 :=
  ⟨347, 1, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_349 (he : Even 349) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 349 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_350 (_ : Even 350) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 350 :=
  ⟨349, 1, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_351 (he : Even 351) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 351 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_352 (_ : Even 352) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 352 :=
  ⟨349, 2, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_353 (he : Even 353) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 353 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_354 (_ : Even 354) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 354 :=
  ⟨353, 1, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_355 (he : Even 355) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 355 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_356 (_ : Even 356) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 356 :=
  ⟨353, 2, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_357 (he : Even 357) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 357 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_358 (_ : Even 358) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 358 :=
  ⟨337, 6, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_359 (he : Even 359) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 359 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_360 (_ : Even 360) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 360 :=
  ⟨359, 1, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_361 (he : Even 361) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 361 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_362 (_ : Even 362) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 362 :=
  ⟨359, 2, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_363 (he : Even 363) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 363 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_364 (_ : Even 364) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 364 :=
  ⟨349, 5, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_365 (he : Even 365) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 365 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_366 (_ : Even 366) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 366 :=
  ⟨311, 10, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_367 (he : Even 367) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 367 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_368 (_ : Even 368) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 368 :=
  ⟨367, 1, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_369 (he : Even 369) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 369 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_370 (_ : Even 370) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 370 :=
  ⟨367, 2, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_371 (he : Even 371) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 371 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_372 (_ : Even 372) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 372 :=
  ⟨317, 10, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_373 (he : Even 373) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 373 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_374 (_ : Even 374) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 374 :=
  ⟨373, 1, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_375 (he : Even 375) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 375 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_376 (_ : Even 376) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 376 :=
  ⟨373, 2, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_377 (he : Even 377) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 377 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_378 (_ : Even 378) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 378 :=
  ⟨53, 25, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_379 (he : Even 379) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 379 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_380 (_ : Even 380) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 380 :=
  ⟨379, 1, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_381 (he : Even 381) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 381 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_382 (_ : Even 382) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 382 :=
  ⟨379, 2, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_383 (he : Even 383) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 383 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_384 (_ : Even 384) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 384 :=
  ⟨383, 1, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_385 (he : Even 385) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 385 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_386 (_ : Even 386) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 386 :=
  ⟨383, 2, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_387 (he : Even 387) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 387 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_388 (_ : Even 388) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 388 :=
  ⟨373, 5, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_389 (he : Even 389) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 389 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_390 (_ : Even 390) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 390 :=
  ⟨389, 1, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_391 (he : Even 391) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 391 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_392 (_ : Even 392) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 392 :=
  ⟨389, 2, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_393 (he : Even 393) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 393 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_394 (_ : Even 394) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 394 :=
  ⟨379, 5, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_395 (he : Even 395) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 395 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_396 (_ : Even 396) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 396 :=
  ⟨71, 25, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_397 (he : Even 397) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 397 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_398 (_ : Even 398) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 398 :=
  ⟨397, 1, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_399 (he : Even 399) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 399 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_400 (_ : Even 400) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 400 :=
  ⟨397, 2, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_401 (he : Even 401) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 401 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_402 (_ : Even 402) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 402 :=
  ⟨401, 1, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_403 (he : Even 403) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 403 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_404 (_ : Even 404) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 404 :=
  ⟨401, 2, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_405 (he : Even 405) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 405 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_406 (_ : Even 406) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 406 :=
  ⟨0, 28, Or.inl rfl, by simp [T]⟩
private theorem exists_407 (he : Even 407) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 407 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_408 (_ : Even 408) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 408 :=
  ⟨353, 10, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_409 (he : Even 409) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 409 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_410 (_ : Even 410) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 410 :=
  ⟨409, 1, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_411 (he : Even 411) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 411 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_412 (_ : Even 412) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 412 :=
  ⟨409, 2, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_413 (he : Even 413) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 413 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_414 (_ : Even 414) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 414 :=
  ⟨359, 10, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_415 (he : Even 415) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 415 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_416 (_ : Even 416) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 416 :=
  ⟨401, 5, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_417 (he : Even 417) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 417 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_418 (_ : Even 418) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 418 :=
  ⟨397, 6, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_419 (he : Even 419) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 419 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_420 (_ : Even 420) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 420 :=
  ⟨419, 1, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_421 (he : Even 421) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 421 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_422 (_ : Even 422) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 422 :=
  ⟨421, 1, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_423 (he : Even 423) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 423 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_424 (_ : Even 424) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 424 :=
  ⟨421, 2, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_425 (he : Even 425) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 425 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_426 (_ : Even 426) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 426 :=
  ⟨173, 22, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_427 (he : Even 427) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 427 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_428 (_ : Even 428) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 428 :=
  ⟨383, 9, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_429 (he : Even 429) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 429 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_430 (_ : Even 430) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 430 :=
  ⟨409, 6, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_431 (he : Even 431) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 431 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_432 (_ : Even 432) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 432 :=
  ⟨431, 1, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_433 (he : Even 433) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 433 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_434 (_ : Even 434) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 434 :=
  ⟨433, 1, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_435 (he : Even 435) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 435 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_436 (_ : Even 436) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 436 :=
  ⟨433, 2, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_437 (he : Even 437) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 437 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_438 (_ : Even 438) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 438 :=
  ⟨383, 10, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_439 (he : Even 439) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 439 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_440 (_ : Even 440) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 440 :=
  ⟨439, 1, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_441 (he : Even 441) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 441 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_442 (_ : Even 442) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 442 :=
  ⟨439, 2, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_443 (he : Even 443) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 443 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_444 (_ : Even 444) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 444 :=
  ⟨443, 1, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_445 (he : Even 445) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 445 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_446 (_ : Even 446) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 446 :=
  ⟨443, 2, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_447 (he : Even 447) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 447 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_448 (_ : Even 448) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 448 :=
  ⟨433, 5, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_449 (he : Even 449) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 449 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_450 (_ : Even 450) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 450 :=
  ⟨449, 1, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_451 (he : Even 451) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 451 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_452 (_ : Even 452) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 452 :=
  ⟨449, 2, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_453 (he : Even 453) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 453 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_454 (_ : Even 454) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 454 :=
  ⟨439, 5, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_455 (he : Even 455) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 455 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_456 (_ : Even 456) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 456 :=
  ⟨401, 10, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_457 (he : Even 457) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 457 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_458 (_ : Even 458) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 458 :=
  ⟨457, 1, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_459 (he : Even 459) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 459 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_460 (_ : Even 460) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 460 :=
  ⟨457, 2, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_461 (he : Even 461) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 461 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_462 (_ : Even 462) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 462 :=
  ⟨461, 1, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_463 (he : Even 463) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 463 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_464 (_ : Even 464) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 464 :=
  ⟨463, 1, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_465 (he : Even 465) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 465 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_466 (_ : Even 466) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 466 :=
  ⟨463, 2, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_467 (he : Even 467) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 467 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_468 (_ : Even 468) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 468 :=
  ⟨467, 1, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_469 (he : Even 469) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 469 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_470 (_ : Even 470) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 470 :=
  ⟨467, 2, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_471 (he : Even 471) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 471 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_472 (_ : Even 472) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 472 :=
  ⟨457, 5, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_473 (he : Even 473) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 473 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_474 (_ : Even 474) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 474 :=
  ⟨419, 10, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_475 (he : Even 475) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 475 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_476 (_ : Even 476) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 476 :=
  ⟨461, 5, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_477 (he : Even 477) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 477 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_478 (_ : Even 478) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 478 :=
  ⟨463, 5, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_479 (he : Even 479) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 479 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_480 (_ : Even 480) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 480 :=
  ⟨479, 1, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_481 (he : Even 481) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 481 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_482 (_ : Even 482) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 482 :=
  ⟨479, 2, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_483 (he : Even 483) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 483 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_484 (_ : Even 484) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 484 :=
  ⟨463, 6, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_485 (he : Even 485) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 485 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_486 (_ : Even 486) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 486 :=
  ⟨431, 10, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_487 (he : Even 487) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 487 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_488 (_ : Even 488) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 488 :=
  ⟨487, 1, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_489 (he : Even 489) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 489 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_490 (_ : Even 490) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 490 :=
  ⟨487, 2, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_491 (he : Even 491) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 491 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_492 (_ : Even 492) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 492 :=
  ⟨491, 1, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_493 (he : Even 493) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 493 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_494 (_ : Even 494) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 494 :=
  ⟨491, 2, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_495 (he : Even 495) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 495 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_496 (_ : Even 496) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 496 :=
  ⟨61, 29, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_497 (he : Even 497) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 497 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_498 (_ : Even 498) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 498 :=
  ⟨443, 10, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_499 (he : Even 499) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 499 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_500 (_ : Even 500) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 500 :=
  ⟨499, 1, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_501 (he : Even 501) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 501 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_502 (_ : Even 502) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 502 :=
  ⟨499, 2, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_503 (he : Even 503) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 503 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_504 (_ : Even 504) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 504 :=
  ⟨503, 1, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_505 (he : Even 505) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 505 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_506 (_ : Even 506) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 506 :=
  ⟨503, 2, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_507 (he : Even 507) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 507 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_508 (_ : Even 508) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 508 :=
  ⟨487, 6, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_509 (he : Even 509) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 509 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_510 (_ : Even 510) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 510 :=
  ⟨509, 1, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_511 (he : Even 511) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 511 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_512 (_ : Even 512) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 512 :=
  ⟨509, 2, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_513 (he : Even 513) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 513 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_514 (_ : Even 514) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 514 :=
  ⟨499, 5, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_515 (he : Even 515) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 515 := by
  rcases he with ⟨j, hj⟩; omega
private theorem exists_516 (_ : Even 516) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 516 :=
  ⟨461, 10, Or.inr (by norm_num), by simp [T]⟩
private theorem exists_block_217_236 (n : ℕ) (hlo : 217 ≤ n) (hhi : n ≤ 236) (he : Even n) :
    ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = n := by
  interval_cases n
  · exact exists_217 he
  · exact exists_218 he
  · exact exists_219 he
  · exact exists_220 he
  · exact exists_221 he
  · exact exists_222 he
  · exact exists_223 he
  · exact exists_224 he
  · exact exists_225 he
  · exact exists_226 he
  · exact exists_227 he
  · exact exists_228 he
  · exact exists_229 he
  · exact exists_230 he
  · exact exists_231 he
  · exact exists_232 he
  · exact exists_233 he
  · exact exists_234 he
  · exact exists_235 he
  · exact exists_236 he
private theorem exists_block_237_256 (n : ℕ) (hlo : 237 ≤ n) (hhi : n ≤ 256) (he : Even n) :
    ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = n := by
  interval_cases n
  · exact exists_237 he
  · exact exists_238 he
  · exact exists_239 he
  · exact exists_240 he
  · exact exists_241 he
  · exact exists_242 he
  · exact exists_243 he
  · exact exists_244 he
  · exact exists_245 he
  · exact exists_246 he
  · exact exists_247 he
  · exact exists_248 he
  · exact exists_249 he
  · exact exists_250 he
  · exact exists_251 he
  · exact exists_252 he
  · exact exists_253 he
  · exact exists_254 he
  · exact exists_255 he
  · exact exists_256 he
private theorem exists_block_257_276 (n : ℕ) (hlo : 257 ≤ n) (hhi : n ≤ 276) (he : Even n) :
    ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = n := by
  interval_cases n
  · exact exists_257 he
  · exact exists_258 he
  · exact exists_259 he
  · exact exists_260 he
  · exact exists_261 he
  · exact exists_262 he
  · exact exists_263 he
  · exact exists_264 he
  · exact exists_265 he
  · exact exists_266 he
  · exact exists_267 he
  · exact exists_268 he
  · exact exists_269 he
  · exact exists_270 he
  · exact exists_271 he
  · exact exists_272 he
  · exact exists_273 he
  · exact exists_274 he
  · exact exists_275 he
  · exact exists_276 he
private theorem exists_block_277_296 (n : ℕ) (hlo : 277 ≤ n) (hhi : n ≤ 296) (he : Even n) :
    ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = n := by
  interval_cases n
  · exact exists_277 he
  · exact exists_278 he
  · exact exists_279 he
  · exact exists_280 he
  · exact exists_281 he
  · exact exists_282 he
  · exact exists_283 he
  · exact exists_284 he
  · exact exists_285 he
  · exact exists_286 he
  · exact exists_287 he
  · exact exists_288 he
  · exact exists_289 he
  · exact exists_290 he
  · exact exists_291 he
  · exact exists_292 he
  · exact exists_293 he
  · exact exists_294 he
  · exact exists_295 he
  · exact exists_296 he
private theorem exists_block_297_316 (n : ℕ) (hlo : 297 ≤ n) (hhi : n ≤ 316) (he : Even n) :
    ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = n := by
  interval_cases n
  · exact exists_297 he
  · exact exists_298 he
  · exact exists_299 he
  · exact exists_300 he
  · exact exists_301 he
  · exact exists_302 he
  · exact exists_303 he
  · exact exists_304 he
  · exact exists_305 he
  · exact exists_306 he
  · exact exists_307 he
  · exact exists_308 he
  · exact exists_309 he
  · exact exists_310 he
  · exact exists_311 he
  · exact exists_312 he
  · exact exists_313 he
  · exact exists_314 he
  · exact exists_315 he
  · exact exists_316 he
private theorem exists_block_317_336 (n : ℕ) (hlo : 317 ≤ n) (hhi : n ≤ 336) (he : Even n) :
    ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = n := by
  interval_cases n
  · exact exists_317 he
  · exact exists_318 he
  · exact exists_319 he
  · exact exists_320 he
  · exact exists_321 he
  · exact exists_322 he
  · exact exists_323 he
  · exact exists_324 he
  · exact exists_325 he
  · exact exists_326 he
  · exact exists_327 he
  · exact exists_328 he
  · exact exists_329 he
  · exact exists_330 he
  · exact exists_331 he
  · exact exists_332 he
  · exact exists_333 he
  · exact exists_334 he
  · exact exists_335 he
  · exact exists_336 he
private theorem exists_block_337_356 (n : ℕ) (hlo : 337 ≤ n) (hhi : n ≤ 356) (he : Even n) :
    ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = n := by
  interval_cases n
  · exact exists_337 he
  · exact exists_338 he
  · exact exists_339 he
  · exact exists_340 he
  · exact exists_341 he
  · exact exists_342 he
  · exact exists_343 he
  · exact exists_344 he
  · exact exists_345 he
  · exact exists_346 he
  · exact exists_347 he
  · exact exists_348 he
  · exact exists_349 he
  · exact exists_350 he
  · exact exists_351 he
  · exact exists_352 he
  · exact exists_353 he
  · exact exists_354 he
  · exact exists_355 he
  · exact exists_356 he
private theorem exists_block_357_376 (n : ℕ) (hlo : 357 ≤ n) (hhi : n ≤ 376) (he : Even n) :
    ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = n := by
  interval_cases n
  · exact exists_357 he
  · exact exists_358 he
  · exact exists_359 he
  · exact exists_360 he
  · exact exists_361 he
  · exact exists_362 he
  · exact exists_363 he
  · exact exists_364 he
  · exact exists_365 he
  · exact exists_366 he
  · exact exists_367 he
  · exact exists_368 he
  · exact exists_369 he
  · exact exists_370 he
  · exact exists_371 he
  · exact exists_372 he
  · exact exists_373 he
  · exact exists_374 he
  · exact exists_375 he
  · exact exists_376 he
private theorem exists_block_377_396 (n : ℕ) (hlo : 377 ≤ n) (hhi : n ≤ 396) (he : Even n) :
    ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = n := by
  interval_cases n
  · exact exists_377 he
  · exact exists_378 he
  · exact exists_379 he
  · exact exists_380 he
  · exact exists_381 he
  · exact exists_382 he
  · exact exists_383 he
  · exact exists_384 he
  · exact exists_385 he
  · exact exists_386 he
  · exact exists_387 he
  · exact exists_388 he
  · exact exists_389 he
  · exact exists_390 he
  · exact exists_391 he
  · exact exists_392 he
  · exact exists_393 he
  · exact exists_394 he
  · exact exists_395 he
  · exact exists_396 he
private theorem exists_block_397_416 (n : ℕ) (hlo : 397 ≤ n) (hhi : n ≤ 416) (he : Even n) :
    ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = n := by
  interval_cases n
  · exact exists_397 he
  · exact exists_398 he
  · exact exists_399 he
  · exact exists_400 he
  · exact exists_401 he
  · exact exists_402 he
  · exact exists_403 he
  · exact exists_404 he
  · exact exists_405 he
  · exact exists_406 he
  · exact exists_407 he
  · exact exists_408 he
  · exact exists_409 he
  · exact exists_410 he
  · exact exists_411 he
  · exact exists_412 he
  · exact exists_413 he
  · exact exists_414 he
  · exact exists_415 he
  · exact exists_416 he
private theorem exists_block_417_436 (n : ℕ) (hlo : 417 ≤ n) (hhi : n ≤ 436) (he : Even n) :
    ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = n := by
  interval_cases n
  · exact exists_417 he
  · exact exists_418 he
  · exact exists_419 he
  · exact exists_420 he
  · exact exists_421 he
  · exact exists_422 he
  · exact exists_423 he
  · exact exists_424 he
  · exact exists_425 he
  · exact exists_426 he
  · exact exists_427 he
  · exact exists_428 he
  · exact exists_429 he
  · exact exists_430 he
  · exact exists_431 he
  · exact exists_432 he
  · exact exists_433 he
  · exact exists_434 he
  · exact exists_435 he
  · exact exists_436 he
private theorem exists_block_437_456 (n : ℕ) (hlo : 437 ≤ n) (hhi : n ≤ 456) (he : Even n) :
    ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = n := by
  interval_cases n
  · exact exists_437 he
  · exact exists_438 he
  · exact exists_439 he
  · exact exists_440 he
  · exact exists_441 he
  · exact exists_442 he
  · exact exists_443 he
  · exact exists_444 he
  · exact exists_445 he
  · exact exists_446 he
  · exact exists_447 he
  · exact exists_448 he
  · exact exists_449 he
  · exact exists_450 he
  · exact exists_451 he
  · exact exists_452 he
  · exact exists_453 he
  · exact exists_454 he
  · exact exists_455 he
  · exact exists_456 he
private theorem exists_block_457_476 (n : ℕ) (hlo : 457 ≤ n) (hhi : n ≤ 476) (he : Even n) :
    ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = n := by
  interval_cases n
  · exact exists_457 he
  · exact exists_458 he
  · exact exists_459 he
  · exact exists_460 he
  · exact exists_461 he
  · exact exists_462 he
  · exact exists_463 he
  · exact exists_464 he
  · exact exists_465 he
  · exact exists_466 he
  · exact exists_467 he
  · exact exists_468 he
  · exact exists_469 he
  · exact exists_470 he
  · exact exists_471 he
  · exact exists_472 he
  · exact exists_473 he
  · exact exists_474 he
  · exact exists_475 he
  · exact exists_476 he
private theorem exists_block_477_496 (n : ℕ) (hlo : 477 ≤ n) (hhi : n ≤ 496) (he : Even n) :
    ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = n := by
  interval_cases n
  · exact exists_477 he
  · exact exists_478 he
  · exact exists_479 he
  · exact exists_480 he
  · exact exists_481 he
  · exact exists_482 he
  · exact exists_483 he
  · exact exists_484 he
  · exact exists_485 he
  · exact exists_486 he
  · exact exists_487 he
  · exact exists_488 he
  · exact exists_489 he
  · exact exists_490 he
  · exact exists_491 he
  · exact exists_492 he
  · exact exists_493 he
  · exact exists_494 he
  · exact exists_495 he
  · exact exists_496 he
private theorem exists_block_497_516 (n : ℕ) (hlo : 497 ≤ n) (hhi : n ≤ 516) (he : Even n) :
    ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = n := by
  interval_cases n
  · exact exists_497 he
  · exact exists_498 he
  · exact exists_499 he
  · exact exists_500 he
  · exact exists_501 he
  · exact exists_502 he
  · exact exists_503 he
  · exact exists_504 he
  · exact exists_505 he
  · exact exists_506 he
  · exact exists_507 he
  · exact exists_508 he
  · exact exists_509 he
  · exact exists_510 he
  · exact exists_511 he
  · exact exists_512 he
  · exact exists_513 he
  · exact exists_514 he
  · exact exists_515 he
  · exact exists_516 he

private theorem exists_of_range (n : ℕ) (hn : 216 < n) (hN : n ≤ 516) (he : Even n) :
    ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = n := by
  rcases Nat.lt_or_ge n 237 with h237 | h237
  · exact exists_block_217_236 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h237) he
  rcases Nat.lt_or_ge n 257 with h257 | h257
  · exact exists_block_237_256 n h237 (Nat.lt_succ_iff.mp h257) he
  rcases Nat.lt_or_ge n 277 with h277 | h277
  · exact exists_block_257_276 n h257 (Nat.lt_succ_iff.mp h277) he
  rcases Nat.lt_or_ge n 297 with h297 | h297
  · exact exists_block_277_296 n h277 (Nat.lt_succ_iff.mp h297) he
  rcases Nat.lt_or_ge n 317 with h317 | h317
  · exact exists_block_297_316 n h297 (Nat.lt_succ_iff.mp h317) he
  rcases Nat.lt_or_ge n 337 with h337 | h337
  · exact exists_block_317_336 n h317 (Nat.lt_succ_iff.mp h337) he
  rcases Nat.lt_or_ge n 357 with h357 | h357
  · exact exists_block_337_356 n h337 (Nat.lt_succ_iff.mp h357) he
  rcases Nat.lt_or_ge n 377 with h377 | h377
  · exact exists_block_357_376 n h357 (Nat.lt_succ_iff.mp h377) he
  rcases Nat.lt_or_ge n 397 with h397 | h397
  · exact exists_block_377_396 n h377 (Nat.lt_succ_iff.mp h397) he
  rcases Nat.lt_or_ge n 417 with h417 | h417
  · exact exists_block_397_416 n h397 (Nat.lt_succ_iff.mp h417) he
  rcases Nat.lt_or_ge n 437 with h437 | h437
  · exact exists_block_417_436 n h417 (Nat.lt_succ_iff.mp h437) he
  rcases Nat.lt_or_ge n 457 with h457 | h457
  · exact exists_block_437_456 n h437 (Nat.lt_succ_iff.mp h457) he
  rcases Nat.lt_or_ge n 477 with h477 | h477
  · exact exists_block_457_476 n h457 (Nat.lt_succ_iff.mp h477) he
  rcases Nat.lt_or_ge n 497 with h497 | h497
  · exact exists_block_477_496 n h477 (Nat.lt_succ_iff.mp h497) he
  exact exists_block_497_516 n h497 hN he

def H1 : Prop :=
  ∀ n : ℕ, 216 < n → n ≤ 516 → Even n → ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = n

def H2 : Prop :=
  ∀ n : ℕ, 516 < n → Even n → ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = n

theorem H1_holds : H1 := by
  intro n hn hN he
  exact exists_of_range n hn hN he

theorem main : H1 → H2 → OMA.R_oeis_a132399_R2.H1 := by
  intro h1 h2 n hn he
  rcases Nat.lt_or_ge 516 n with h | h
  · exact h2 n h he
  · exact h1 n hn h he

end OMA.R_oeis_a132399_R2_H1_R1
