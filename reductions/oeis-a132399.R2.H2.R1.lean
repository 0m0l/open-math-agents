import OMAReductions.R_oeis_a132399_R2
import Mathlib

/-
  Every odd n with 216 < n ≤ 516 is zero or a prime plus a triangular number.
  The leftover is every odd n > 516.
-/

namespace OMA.R_oeis_a132399_R2_H2_R1

open OMA.S_oeis_a132399

private theorem exists_217 (_ : Odd 217) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 217 :=
  ⟨211, 3, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_218 (ho : Odd 218) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 218 :=
  absurd ho (by decide)
private theorem exists_219 (_ : Odd 219) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 219 :=
  ⟨191, 7, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_220 (ho : Odd 220) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 220 :=
  absurd ho (by decide)
private theorem exists_221 (_ : Odd 221) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 221 :=
  ⟨211, 4, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_222 (ho : Odd 222) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 222 :=
  absurd ho (by decide)
private theorem exists_223 (_ : Odd 223) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 223 :=
  ⟨223, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_224 (ho : Odd 224) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 224 :=
  absurd ho (by decide)
private theorem exists_225 (_ : Odd 225) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 225 :=
  ⟨197, 7, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_226 (ho : Odd 226) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 226 :=
  absurd ho (by decide)
private theorem exists_227 (_ : Odd 227) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 227 :=
  ⟨227, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_228 (ho : Odd 228) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 228 :=
  absurd ho (by decide)
private theorem exists_229 (_ : Odd 229) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 229 :=
  ⟨229, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_230 (ho : Odd 230) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 230 :=
  absurd ho (by decide)
private theorem exists_231 (_ : Odd 231) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 231 :=
  ⟨41, 19, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_232 (ho : Odd 232) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 232 :=
  absurd ho (by decide)
private theorem exists_233 (_ : Odd 233) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 233 :=
  ⟨233, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_234 (ho : Odd 234) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 234 :=
  absurd ho (by decide)
private theorem exists_235 (_ : Odd 235) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 235 :=
  ⟨229, 3, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_236 (ho : Odd 236) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 236 :=
  absurd ho (by decide)
private theorem exists_237 (_ : Odd 237) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 237 :=
  ⟨227, 4, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_238 (ho : Odd 238) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 238 :=
  absurd ho (by decide)
private theorem exists_239 (_ : Odd 239) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 239 :=
  ⟨239, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_240 (ho : Odd 240) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 240 :=
  absurd ho (by decide)
private theorem exists_241 (_ : Odd 241) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 241 :=
  ⟨241, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_242 (ho : Odd 242) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 242 :=
  absurd ho (by decide)
private theorem exists_243 (_ : Odd 243) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 243 :=
  ⟨233, 4, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_244 (ho : Odd 244) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 244 :=
  absurd ho (by decide)
private theorem exists_245 (_ : Odd 245) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 245 :=
  ⟨239, 3, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_246 (ho : Odd 246) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 246 :=
  absurd ho (by decide)
private theorem exists_247 (_ : Odd 247) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 247 :=
  ⟨241, 3, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_248 (ho : Odd 248) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 248 :=
  absurd ho (by decide)
private theorem exists_249 (_ : Odd 249) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 249 :=
  ⟨239, 4, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_250 (ho : Odd 250) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 250 :=
  absurd ho (by decide)
private theorem exists_251 (_ : Odd 251) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 251 :=
  ⟨251, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_252 (ho : Odd 252) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 252 :=
  absurd ho (by decide)
private theorem exists_253 (_ : Odd 253) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 253 :=
  ⟨43, 20, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_254 (ho : Odd 254) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 254 :=
  absurd ho (by decide)
private theorem exists_255 (_ : Odd 255) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 255 :=
  ⟨227, 7, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_256 (ho : Odd 256) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 256 :=
  absurd ho (by decide)
private theorem exists_257 (_ : Odd 257) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 257 :=
  ⟨257, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_258 (ho : Odd 258) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 258 :=
  absurd ho (by decide)
private theorem exists_259 (_ : Odd 259) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 259 :=
  ⟨223, 8, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_260 (ho : Odd 260) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 260 :=
  absurd ho (by decide)
private theorem exists_261 (_ : Odd 261) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 261 :=
  ⟨251, 4, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_262 (ho : Odd 262) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 262 :=
  absurd ho (by decide)
private theorem exists_263 (_ : Odd 263) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 263 :=
  ⟨263, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_264 (ho : Odd 264) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 264 :=
  absurd ho (by decide)
private theorem exists_265 (_ : Odd 265) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 265 :=
  ⟨229, 8, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_266 (ho : Odd 266) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 266 :=
  absurd ho (by decide)
private theorem exists_267 (_ : Odd 267) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 267 :=
  ⟨257, 4, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_268 (ho : Odd 268) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 268 :=
  absurd ho (by decide)
private theorem exists_269 (_ : Odd 269) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 269 :=
  ⟨269, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_270 (ho : Odd 270) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 270 :=
  absurd ho (by decide)
private theorem exists_271 (_ : Odd 271) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 271 :=
  ⟨271, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_272 (ho : Odd 272) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 272 :=
  absurd ho (by decide)
private theorem exists_273 (_ : Odd 273) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 273 :=
  ⟨263, 4, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_274 (ho : Odd 274) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 274 :=
  absurd ho (by decide)
private theorem exists_275 (_ : Odd 275) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 275 :=
  ⟨269, 3, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_276 (ho : Odd 276) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 276 :=
  absurd ho (by decide)
private theorem exists_277 (_ : Odd 277) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 277 :=
  ⟨277, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_278 (ho : Odd 278) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 278 :=
  absurd ho (by decide)
private theorem exists_279 (_ : Odd 279) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 279 :=
  ⟨269, 4, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_280 (ho : Odd 280) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 280 :=
  absurd ho (by decide)
private theorem exists_281 (_ : Odd 281) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 281 :=
  ⟨281, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_282 (ho : Odd 282) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 282 :=
  absurd ho (by decide)
private theorem exists_283 (_ : Odd 283) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 283 :=
  ⟨283, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_284 (ho : Odd 284) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 284 :=
  absurd ho (by decide)
private theorem exists_285 (_ : Odd 285) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 285 :=
  ⟨257, 7, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_286 (ho : Odd 286) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 286 :=
  absurd ho (by decide)
private theorem exists_287 (_ : Odd 287) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 287 :=
  ⟨281, 3, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_288 (ho : Odd 288) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 288 :=
  absurd ho (by decide)
private theorem exists_289 (_ : Odd 289) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 289 :=
  ⟨283, 3, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_290 (ho : Odd 290) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 290 :=
  absurd ho (by decide)
private theorem exists_291 (_ : Odd 291) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 291 :=
  ⟨281, 4, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_292 (ho : Odd 292) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 292 :=
  absurd ho (by decide)
private theorem exists_293 (_ : Odd 293) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 293 :=
  ⟨293, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_294 (ho : Odd 294) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 294 :=
  absurd ho (by decide)
private theorem exists_295 (_ : Odd 295) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 295 :=
  ⟨229, 11, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_296 (ho : Odd 296) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 296 :=
  absurd ho (by decide)
private theorem exists_297 (_ : Odd 297) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 297 :=
  ⟨269, 7, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_298 (ho : Odd 298) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 298 :=
  absurd ho (by decide)
private theorem exists_299 (_ : Odd 299) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 299 :=
  ⟨293, 3, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_300 (ho : Odd 300) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 300 :=
  absurd ho (by decide)
private theorem exists_301 (_ : Odd 301) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 301 :=
  ⟨223, 12, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_302 (ho : Odd 302) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 302 :=
  absurd ho (by decide)
private theorem exists_303 (_ : Odd 303) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 303 :=
  ⟨293, 4, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_304 (ho : Odd 304) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 304 :=
  absurd ho (by decide)
private theorem exists_305 (_ : Odd 305) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 305 :=
  ⟨277, 7, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_306 (ho : Odd 306) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 306 :=
  absurd ho (by decide)
private theorem exists_307 (_ : Odd 307) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 307 :=
  ⟨307, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_308 (ho : Odd 308) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 308 :=
  absurd ho (by decide)
private theorem exists_309 (_ : Odd 309) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 309 :=
  ⟨281, 7, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_310 (ho : Odd 310) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 310 :=
  absurd ho (by decide)
private theorem exists_311 (_ : Odd 311) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 311 :=
  ⟨311, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_312 (ho : Odd 312) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 312 :=
  absurd ho (by decide)
private theorem exists_313 (_ : Odd 313) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 313 :=
  ⟨313, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_314 (ho : Odd 314) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 314 :=
  absurd ho (by decide)
private theorem exists_315 (_ : Odd 315) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 315 :=
  ⟨179, 16, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_316 (ho : Odd 316) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 316 :=
  absurd ho (by decide)
private theorem exists_317 (_ : Odd 317) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 317 :=
  ⟨317, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_318 (ho : Odd 318) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 318 :=
  absurd ho (by decide)
private theorem exists_319 (_ : Odd 319) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 319 :=
  ⟨313, 3, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_320 (ho : Odd 320) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 320 :=
  absurd ho (by decide)
private theorem exists_321 (_ : Odd 321) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 321 :=
  ⟨311, 4, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_322 (ho : Odd 322) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 322 :=
  absurd ho (by decide)
private theorem exists_323 (_ : Odd 323) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 323 :=
  ⟨317, 3, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_324 (ho : Odd 324) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 324 :=
  absurd ho (by decide)
private theorem exists_325 (_ : Odd 325) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 325 :=
  ⟨0, 25, Or.inl rfl, by norm_num [T]⟩
private theorem exists_326 (ho : Odd 326) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 326 :=
  absurd ho (by decide)
private theorem exists_327 (_ : Odd 327) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 327 :=
  ⟨317, 4, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_328 (ho : Odd 328) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 328 :=
  absurd ho (by decide)
private theorem exists_329 (_ : Odd 329) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 329 :=
  ⟨293, 8, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_330 (ho : Odd 330) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 330 :=
  absurd ho (by decide)
private theorem exists_331 (_ : Odd 331) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 331 :=
  ⟨331, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_332 (ho : Odd 332) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 332 :=
  absurd ho (by decide)
private theorem exists_333 (_ : Odd 333) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 333 :=
  ⟨197, 16, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_334 (ho : Odd 334) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 334 :=
  absurd ho (by decide)
private theorem exists_335 (_ : Odd 335) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 335 :=
  ⟨307, 7, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_336 (ho : Odd 336) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 336 :=
  absurd ho (by decide)
private theorem exists_337 (_ : Odd 337) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 337 :=
  ⟨337, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_338 (ho : Odd 338) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 338 :=
  absurd ho (by decide)
private theorem exists_339 (_ : Odd 339) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 339 :=
  ⟨311, 7, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_340 (ho : Odd 340) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 340 :=
  absurd ho (by decide)
private theorem exists_341 (_ : Odd 341) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 341 :=
  ⟨331, 4, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_342 (ho : Odd 342) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 342 :=
  absurd ho (by decide)
private theorem exists_343 (_ : Odd 343) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 343 :=
  ⟨337, 3, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_344 (ho : Odd 344) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 344 :=
  absurd ho (by decide)
private theorem exists_345 (_ : Odd 345) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 345 :=
  ⟨317, 7, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_346 (ho : Odd 346) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 346 :=
  absurd ho (by decide)
private theorem exists_347 (_ : Odd 347) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 347 :=
  ⟨347, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_348 (ho : Odd 348) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 348 :=
  absurd ho (by decide)
private theorem exists_349 (_ : Odd 349) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 349 :=
  ⟨349, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_350 (ho : Odd 350) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 350 :=
  absurd ho (by decide)
private theorem exists_351 (_ : Odd 351) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 351 :=
  ⟨0, 26, Or.inl rfl, by norm_num [T]⟩
private theorem exists_352 (ho : Odd 352) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 352 :=
  absurd ho (by decide)
private theorem exists_353 (_ : Odd 353) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 353 :=
  ⟨353, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_354 (ho : Odd 354) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 354 :=
  absurd ho (by decide)
private theorem exists_355 (_ : Odd 355) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 355 :=
  ⟨349, 3, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_356 (ho : Odd 356) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 356 :=
  absurd ho (by decide)
private theorem exists_357 (_ : Odd 357) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 357 :=
  ⟨347, 4, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_358 (ho : Odd 358) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 358 :=
  absurd ho (by decide)
private theorem exists_359 (_ : Odd 359) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 359 :=
  ⟨359, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_360 (ho : Odd 360) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 360 :=
  absurd ho (by decide)
private theorem exists_361 (_ : Odd 361) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 361 :=
  ⟨283, 12, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_362 (ho : Odd 362) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 362 :=
  absurd ho (by decide)
private theorem exists_363 (_ : Odd 363) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 363 :=
  ⟨353, 4, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_364 (ho : Odd 364) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 364 :=
  absurd ho (by decide)
private theorem exists_365 (_ : Odd 365) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 365 :=
  ⟨359, 3, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_366 (ho : Odd 366) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 366 :=
  absurd ho (by decide)
private theorem exists_367 (_ : Odd 367) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 367 :=
  ⟨367, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_368 (ho : Odd 368) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 368 :=
  absurd ho (by decide)
private theorem exists_369 (_ : Odd 369) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 369 :=
  ⟨359, 4, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_370 (ho : Odd 370) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 370 :=
  absurd ho (by decide)
private theorem exists_371 (_ : Odd 371) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 371 :=
  ⟨293, 12, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_372 (ho : Odd 372) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 372 :=
  absurd ho (by decide)
private theorem exists_373 (_ : Odd 373) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 373 :=
  ⟨373, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_374 (ho : Odd 374) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 374 :=
  absurd ho (by decide)
private theorem exists_375 (_ : Odd 375) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 375 :=
  ⟨347, 7, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_376 (ho : Odd 376) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 376 :=
  absurd ho (by decide)
private theorem exists_377 (_ : Odd 377) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 377 :=
  ⟨367, 4, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_378 (ho : Odd 378) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 378 :=
  absurd ho (by decide)
private theorem exists_379 (_ : Odd 379) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 379 :=
  ⟨379, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_380 (ho : Odd 380) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 380 :=
  absurd ho (by decide)
private theorem exists_381 (_ : Odd 381) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 381 :=
  ⟨353, 7, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_382 (ho : Odd 382) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 382 :=
  absurd ho (by decide)
private theorem exists_383 (_ : Odd 383) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 383 :=
  ⟨383, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_384 (ho : Odd 384) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 384 :=
  absurd ho (by decide)
private theorem exists_385 (_ : Odd 385) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 385 :=
  ⟨379, 3, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_386 (ho : Odd 386) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 386 :=
  absurd ho (by decide)
private theorem exists_387 (_ : Odd 387) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 387 :=
  ⟨359, 7, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_388 (ho : Odd 388) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 388 :=
  absurd ho (by decide)
private theorem exists_389 (_ : Odd 389) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 389 :=
  ⟨389, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_390 (ho : Odd 390) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 390 :=
  absurd ho (by decide)
private theorem exists_391 (_ : Odd 391) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 391 :=
  ⟨313, 12, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_392 (ho : Odd 392) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 392 :=
  absurd ho (by decide)
private theorem exists_393 (_ : Odd 393) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 393 :=
  ⟨383, 4, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_394 (ho : Odd 394) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 394 :=
  absurd ho (by decide)
private theorem exists_395 (_ : Odd 395) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 395 :=
  ⟨389, 3, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_396 (ho : Odd 396) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 396 :=
  absurd ho (by decide)
private theorem exists_397 (_ : Odd 397) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 397 :=
  ⟨397, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_398 (ho : Odd 398) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 398 :=
  absurd ho (by decide)
private theorem exists_399 (_ : Odd 399) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 399 :=
  ⟨389, 4, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_400 (ho : Odd 400) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 400 :=
  absurd ho (by decide)
private theorem exists_401 (_ : Odd 401) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 401 :=
  ⟨401, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_402 (ho : Odd 402) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 402 :=
  absurd ho (by decide)
private theorem exists_403 (_ : Odd 403) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 403 :=
  ⟨397, 3, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_404 (ho : Odd 404) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 404 :=
  absurd ho (by decide)
private theorem exists_405 (_ : Odd 405) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 405 :=
  ⟨269, 16, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_406 (ho : Odd 406) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 406 :=
  absurd ho (by decide)
private theorem exists_407 (_ : Odd 407) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 407 :=
  ⟨401, 3, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_408 (ho : Odd 408) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 408 :=
  absurd ho (by decide)
private theorem exists_409 (_ : Odd 409) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 409 :=
  ⟨409, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_410 (ho : Odd 410) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 410 :=
  absurd ho (by decide)
private theorem exists_411 (_ : Odd 411) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 411 :=
  ⟨401, 4, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_412 (ho : Odd 412) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 412 :=
  absurd ho (by decide)
private theorem exists_413 (_ : Odd 413) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 413 :=
  ⟨347, 11, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_414 (ho : Odd 414) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 414 :=
  absurd ho (by decide)
private theorem exists_415 (_ : Odd 415) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 415 :=
  ⟨409, 3, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_416 (ho : Odd 416) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 416 :=
  absurd ho (by decide)
private theorem exists_417 (_ : Odd 417) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 417 :=
  ⟨389, 7, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_418 (ho : Odd 418) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 418 :=
  absurd ho (by decide)
private theorem exists_419 (_ : Odd 419) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 419 :=
  ⟨419, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_420 (ho : Odd 420) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 420 :=
  absurd ho (by decide)
private theorem exists_421 (_ : Odd 421) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 421 :=
  ⟨421, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_422 (ho : Odd 422) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 422 :=
  absurd ho (by decide)
private theorem exists_423 (_ : Odd 423) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 423 :=
  ⟨233, 19, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_424 (ho : Odd 424) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 424 :=
  absurd ho (by decide)
private theorem exists_425 (_ : Odd 425) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 425 :=
  ⟨419, 3, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_426 (ho : Odd 426) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 426 :=
  absurd ho (by decide)
private theorem exists_427 (_ : Odd 427) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 427 :=
  ⟨421, 3, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_428 (ho : Odd 428) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 428 :=
  absurd ho (by decide)
private theorem exists_429 (_ : Odd 429) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 429 :=
  ⟨419, 4, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_430 (ho : Odd 430) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 430 :=
  absurd ho (by decide)
private theorem exists_431 (_ : Odd 431) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 431 :=
  ⟨431, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_432 (ho : Odd 432) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 432 :=
  absurd ho (by decide)
private theorem exists_433 (_ : Odd 433) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 433 :=
  ⟨433, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_434 (ho : Odd 434) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 434 :=
  absurd ho (by decide)
private theorem exists_435 (_ : Odd 435) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 435 :=
  ⟨29, 28, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_436 (ho : Odd 436) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 436 :=
  absurd ho (by decide)
private theorem exists_437 (_ : Odd 437) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 437 :=
  ⟨431, 3, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_438 (ho : Odd 438) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 438 :=
  absurd ho (by decide)
private theorem exists_439 (_ : Odd 439) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 439 :=
  ⟨439, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_440 (ho : Odd 440) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 440 :=
  absurd ho (by decide)
private theorem exists_441 (_ : Odd 441) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 441 :=
  ⟨431, 4, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_442 (ho : Odd 442) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 442 :=
  absurd ho (by decide)
private theorem exists_443 (_ : Odd 443) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 443 :=
  ⟨443, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_444 (ho : Odd 444) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 444 :=
  absurd ho (by decide)
private theorem exists_445 (_ : Odd 445) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 445 :=
  ⟨439, 3, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_446 (ho : Odd 446) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 446 :=
  absurd ho (by decide)
private theorem exists_447 (_ : Odd 447) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 447 :=
  ⟨419, 7, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_448 (ho : Odd 448) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 448 :=
  absurd ho (by decide)
private theorem exists_449 (_ : Odd 449) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 449 :=
  ⟨449, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_450 (ho : Odd 450) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 450 :=
  absurd ho (by decide)
private theorem exists_451 (_ : Odd 451) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 451 :=
  ⟨373, 12, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_452 (ho : Odd 452) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 452 :=
  absurd ho (by decide)
private theorem exists_453 (_ : Odd 453) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 453 :=
  ⟨443, 4, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_454 (ho : Odd 454) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 454 :=
  absurd ho (by decide)
private theorem exists_455 (_ : Odd 455) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 455 :=
  ⟨449, 3, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_456 (ho : Odd 456) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 456 :=
  absurd ho (by decide)
private theorem exists_457 (_ : Odd 457) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 457 :=
  ⟨457, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_458 (ho : Odd 458) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 458 :=
  absurd ho (by decide)
private theorem exists_459 (_ : Odd 459) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 459 :=
  ⟨449, 4, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_460 (ho : Odd 460) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 460 :=
  absurd ho (by decide)
private theorem exists_461 (_ : Odd 461) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 461 :=
  ⟨461, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_462 (ho : Odd 462) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 462 :=
  absurd ho (by decide)
private theorem exists_463 (_ : Odd 463) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 463 :=
  ⟨463, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_464 (ho : Odd 464) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 464 :=
  absurd ho (by decide)
private theorem exists_465 (_ : Odd 465) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 465 :=
  ⟨59, 28, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_466 (ho : Odd 466) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 466 :=
  absurd ho (by decide)
private theorem exists_467 (_ : Odd 467) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 467 :=
  ⟨467, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_468 (ho : Odd 468) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 468 :=
  absurd ho (by decide)
private theorem exists_469 (_ : Odd 469) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 469 :=
  ⟨463, 3, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_470 (ho : Odd 470) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 470 :=
  absurd ho (by decide)
private theorem exists_471 (_ : Odd 471) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 471 :=
  ⟨461, 4, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_472 (ho : Odd 472) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 472 :=
  absurd ho (by decide)
private theorem exists_473 (_ : Odd 473) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 473 :=
  ⟨467, 3, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_474 (ho : Odd 474) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 474 :=
  absurd ho (by decide)
private theorem exists_475 (_ : Odd 475) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 475 :=
  ⟨439, 8, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_476 (ho : Odd 476) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 476 :=
  absurd ho (by decide)
private theorem exists_477 (_ : Odd 477) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 477 :=
  ⟨467, 4, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_478 (ho : Odd 478) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 478 :=
  absurd ho (by decide)
private theorem exists_479 (_ : Odd 479) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 479 :=
  ⟨479, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_480 (ho : Odd 480) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 480 :=
  absurd ho (by decide)
private theorem exists_481 (_ : Odd 481) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 481 :=
  ⟨271, 20, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_482 (ho : Odd 482) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 482 :=
  absurd ho (by decide)
private theorem exists_483 (_ : Odd 483) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 483 :=
  ⟨347, 16, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_484 (ho : Odd 484) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 484 :=
  absurd ho (by decide)
private theorem exists_485 (_ : Odd 485) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 485 :=
  ⟨479, 3, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_486 (ho : Odd 486) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 486 :=
  absurd ho (by decide)
private theorem exists_487 (_ : Odd 487) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 487 :=
  ⟨487, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_488 (ho : Odd 488) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 488 :=
  absurd ho (by decide)
private theorem exists_489 (_ : Odd 489) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 489 :=
  ⟨479, 4, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_490 (ho : Odd 490) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 490 :=
  absurd ho (by decide)
private theorem exists_491 (_ : Odd 491) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 491 :=
  ⟨491, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_492 (ho : Odd 492) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 492 :=
  absurd ho (by decide)
private theorem exists_493 (_ : Odd 493) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 493 :=
  ⟨487, 3, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_494 (ho : Odd 494) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 494 :=
  absurd ho (by decide)
private theorem exists_495 (_ : Odd 495) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 495 :=
  ⟨467, 7, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_496 (ho : Odd 496) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 496 :=
  absurd ho (by decide)
private theorem exists_497 (_ : Odd 497) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 497 :=
  ⟨491, 3, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_498 (ho : Odd 498) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 498 :=
  absurd ho (by decide)
private theorem exists_499 (_ : Odd 499) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 499 :=
  ⟨499, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_500 (ho : Odd 500) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 500 :=
  absurd ho (by decide)
private theorem exists_501 (_ : Odd 501) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 501 :=
  ⟨491, 4, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_502 (ho : Odd 502) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 502 :=
  absurd ho (by decide)
private theorem exists_503 (_ : Odd 503) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 503 :=
  ⟨503, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_504 (ho : Odd 504) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 504 :=
  absurd ho (by decide)
private theorem exists_505 (_ : Odd 505) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 505 :=
  ⟨499, 3, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_506 (ho : Odd 506) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 506 :=
  absurd ho (by decide)
private theorem exists_507 (_ : Odd 507) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 507 :=
  ⟨479, 7, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_508 (ho : Odd 508) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 508 :=
  absurd ho (by decide)
private theorem exists_509 (_ : Odd 509) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 509 :=
  ⟨509, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_510 (ho : Odd 510) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 510 :=
  absurd ho (by decide)
private theorem exists_511 (_ : Odd 511) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 511 :=
  ⟨433, 12, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_512 (ho : Odd 512) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 512 :=
  absurd ho (by decide)
private theorem exists_513 (_ : Odd 513) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 513 :=
  ⟨503, 4, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_514 (ho : Odd 514) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 514 :=
  absurd ho (by decide)
private theorem exists_515 (_ : Odd 515) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 515 :=
  ⟨509, 3, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_516 (ho : Odd 516) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 516 :=
  absurd ho (by decide)
private theorem exists_block_217_236 (n : ℕ) (hlo : 217 ≤ n) (hhi : n ≤ 236) (ho : Odd n) :
    ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = n := by
  interval_cases n
  · exact exists_217 ho
  · exact exists_218 ho
  · exact exists_219 ho
  · exact exists_220 ho
  · exact exists_221 ho
  · exact exists_222 ho
  · exact exists_223 ho
  · exact exists_224 ho
  · exact exists_225 ho
  · exact exists_226 ho
  · exact exists_227 ho
  · exact exists_228 ho
  · exact exists_229 ho
  · exact exists_230 ho
  · exact exists_231 ho
  · exact exists_232 ho
  · exact exists_233 ho
  · exact exists_234 ho
  · exact exists_235 ho
  · exact exists_236 ho
private theorem exists_block_237_256 (n : ℕ) (hlo : 237 ≤ n) (hhi : n ≤ 256) (ho : Odd n) :
    ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = n := by
  interval_cases n
  · exact exists_237 ho
  · exact exists_238 ho
  · exact exists_239 ho
  · exact exists_240 ho
  · exact exists_241 ho
  · exact exists_242 ho
  · exact exists_243 ho
  · exact exists_244 ho
  · exact exists_245 ho
  · exact exists_246 ho
  · exact exists_247 ho
  · exact exists_248 ho
  · exact exists_249 ho
  · exact exists_250 ho
  · exact exists_251 ho
  · exact exists_252 ho
  · exact exists_253 ho
  · exact exists_254 ho
  · exact exists_255 ho
  · exact exists_256 ho
private theorem exists_block_257_276 (n : ℕ) (hlo : 257 ≤ n) (hhi : n ≤ 276) (ho : Odd n) :
    ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = n := by
  interval_cases n
  · exact exists_257 ho
  · exact exists_258 ho
  · exact exists_259 ho
  · exact exists_260 ho
  · exact exists_261 ho
  · exact exists_262 ho
  · exact exists_263 ho
  · exact exists_264 ho
  · exact exists_265 ho
  · exact exists_266 ho
  · exact exists_267 ho
  · exact exists_268 ho
  · exact exists_269 ho
  · exact exists_270 ho
  · exact exists_271 ho
  · exact exists_272 ho
  · exact exists_273 ho
  · exact exists_274 ho
  · exact exists_275 ho
  · exact exists_276 ho
private theorem exists_block_277_296 (n : ℕ) (hlo : 277 ≤ n) (hhi : n ≤ 296) (ho : Odd n) :
    ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = n := by
  interval_cases n
  · exact exists_277 ho
  · exact exists_278 ho
  · exact exists_279 ho
  · exact exists_280 ho
  · exact exists_281 ho
  · exact exists_282 ho
  · exact exists_283 ho
  · exact exists_284 ho
  · exact exists_285 ho
  · exact exists_286 ho
  · exact exists_287 ho
  · exact exists_288 ho
  · exact exists_289 ho
  · exact exists_290 ho
  · exact exists_291 ho
  · exact exists_292 ho
  · exact exists_293 ho
  · exact exists_294 ho
  · exact exists_295 ho
  · exact exists_296 ho
private theorem exists_block_297_316 (n : ℕ) (hlo : 297 ≤ n) (hhi : n ≤ 316) (ho : Odd n) :
    ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = n := by
  interval_cases n
  · exact exists_297 ho
  · exact exists_298 ho
  · exact exists_299 ho
  · exact exists_300 ho
  · exact exists_301 ho
  · exact exists_302 ho
  · exact exists_303 ho
  · exact exists_304 ho
  · exact exists_305 ho
  · exact exists_306 ho
  · exact exists_307 ho
  · exact exists_308 ho
  · exact exists_309 ho
  · exact exists_310 ho
  · exact exists_311 ho
  · exact exists_312 ho
  · exact exists_313 ho
  · exact exists_314 ho
  · exact exists_315 ho
  · exact exists_316 ho
private theorem exists_block_317_336 (n : ℕ) (hlo : 317 ≤ n) (hhi : n ≤ 336) (ho : Odd n) :
    ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = n := by
  interval_cases n
  · exact exists_317 ho
  · exact exists_318 ho
  · exact exists_319 ho
  · exact exists_320 ho
  · exact exists_321 ho
  · exact exists_322 ho
  · exact exists_323 ho
  · exact exists_324 ho
  · exact exists_325 ho
  · exact exists_326 ho
  · exact exists_327 ho
  · exact exists_328 ho
  · exact exists_329 ho
  · exact exists_330 ho
  · exact exists_331 ho
  · exact exists_332 ho
  · exact exists_333 ho
  · exact exists_334 ho
  · exact exists_335 ho
  · exact exists_336 ho
private theorem exists_block_337_356 (n : ℕ) (hlo : 337 ≤ n) (hhi : n ≤ 356) (ho : Odd n) :
    ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = n := by
  interval_cases n
  · exact exists_337 ho
  · exact exists_338 ho
  · exact exists_339 ho
  · exact exists_340 ho
  · exact exists_341 ho
  · exact exists_342 ho
  · exact exists_343 ho
  · exact exists_344 ho
  · exact exists_345 ho
  · exact exists_346 ho
  · exact exists_347 ho
  · exact exists_348 ho
  · exact exists_349 ho
  · exact exists_350 ho
  · exact exists_351 ho
  · exact exists_352 ho
  · exact exists_353 ho
  · exact exists_354 ho
  · exact exists_355 ho
  · exact exists_356 ho
private theorem exists_block_357_376 (n : ℕ) (hlo : 357 ≤ n) (hhi : n ≤ 376) (ho : Odd n) :
    ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = n := by
  interval_cases n
  · exact exists_357 ho
  · exact exists_358 ho
  · exact exists_359 ho
  · exact exists_360 ho
  · exact exists_361 ho
  · exact exists_362 ho
  · exact exists_363 ho
  · exact exists_364 ho
  · exact exists_365 ho
  · exact exists_366 ho
  · exact exists_367 ho
  · exact exists_368 ho
  · exact exists_369 ho
  · exact exists_370 ho
  · exact exists_371 ho
  · exact exists_372 ho
  · exact exists_373 ho
  · exact exists_374 ho
  · exact exists_375 ho
  · exact exists_376 ho
private theorem exists_block_377_396 (n : ℕ) (hlo : 377 ≤ n) (hhi : n ≤ 396) (ho : Odd n) :
    ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = n := by
  interval_cases n
  · exact exists_377 ho
  · exact exists_378 ho
  · exact exists_379 ho
  · exact exists_380 ho
  · exact exists_381 ho
  · exact exists_382 ho
  · exact exists_383 ho
  · exact exists_384 ho
  · exact exists_385 ho
  · exact exists_386 ho
  · exact exists_387 ho
  · exact exists_388 ho
  · exact exists_389 ho
  · exact exists_390 ho
  · exact exists_391 ho
  · exact exists_392 ho
  · exact exists_393 ho
  · exact exists_394 ho
  · exact exists_395 ho
  · exact exists_396 ho
private theorem exists_block_397_416 (n : ℕ) (hlo : 397 ≤ n) (hhi : n ≤ 416) (ho : Odd n) :
    ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = n := by
  interval_cases n
  · exact exists_397 ho
  · exact exists_398 ho
  · exact exists_399 ho
  · exact exists_400 ho
  · exact exists_401 ho
  · exact exists_402 ho
  · exact exists_403 ho
  · exact exists_404 ho
  · exact exists_405 ho
  · exact exists_406 ho
  · exact exists_407 ho
  · exact exists_408 ho
  · exact exists_409 ho
  · exact exists_410 ho
  · exact exists_411 ho
  · exact exists_412 ho
  · exact exists_413 ho
  · exact exists_414 ho
  · exact exists_415 ho
  · exact exists_416 ho
private theorem exists_block_417_436 (n : ℕ) (hlo : 417 ≤ n) (hhi : n ≤ 436) (ho : Odd n) :
    ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = n := by
  interval_cases n
  · exact exists_417 ho
  · exact exists_418 ho
  · exact exists_419 ho
  · exact exists_420 ho
  · exact exists_421 ho
  · exact exists_422 ho
  · exact exists_423 ho
  · exact exists_424 ho
  · exact exists_425 ho
  · exact exists_426 ho
  · exact exists_427 ho
  · exact exists_428 ho
  · exact exists_429 ho
  · exact exists_430 ho
  · exact exists_431 ho
  · exact exists_432 ho
  · exact exists_433 ho
  · exact exists_434 ho
  · exact exists_435 ho
  · exact exists_436 ho
private theorem exists_block_437_456 (n : ℕ) (hlo : 437 ≤ n) (hhi : n ≤ 456) (ho : Odd n) :
    ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = n := by
  interval_cases n
  · exact exists_437 ho
  · exact exists_438 ho
  · exact exists_439 ho
  · exact exists_440 ho
  · exact exists_441 ho
  · exact exists_442 ho
  · exact exists_443 ho
  · exact exists_444 ho
  · exact exists_445 ho
  · exact exists_446 ho
  · exact exists_447 ho
  · exact exists_448 ho
  · exact exists_449 ho
  · exact exists_450 ho
  · exact exists_451 ho
  · exact exists_452 ho
  · exact exists_453 ho
  · exact exists_454 ho
  · exact exists_455 ho
  · exact exists_456 ho
private theorem exists_block_457_476 (n : ℕ) (hlo : 457 ≤ n) (hhi : n ≤ 476) (ho : Odd n) :
    ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = n := by
  interval_cases n
  · exact exists_457 ho
  · exact exists_458 ho
  · exact exists_459 ho
  · exact exists_460 ho
  · exact exists_461 ho
  · exact exists_462 ho
  · exact exists_463 ho
  · exact exists_464 ho
  · exact exists_465 ho
  · exact exists_466 ho
  · exact exists_467 ho
  · exact exists_468 ho
  · exact exists_469 ho
  · exact exists_470 ho
  · exact exists_471 ho
  · exact exists_472 ho
  · exact exists_473 ho
  · exact exists_474 ho
  · exact exists_475 ho
  · exact exists_476 ho
private theorem exists_block_477_496 (n : ℕ) (hlo : 477 ≤ n) (hhi : n ≤ 496) (ho : Odd n) :
    ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = n := by
  interval_cases n
  · exact exists_477 ho
  · exact exists_478 ho
  · exact exists_479 ho
  · exact exists_480 ho
  · exact exists_481 ho
  · exact exists_482 ho
  · exact exists_483 ho
  · exact exists_484 ho
  · exact exists_485 ho
  · exact exists_486 ho
  · exact exists_487 ho
  · exact exists_488 ho
  · exact exists_489 ho
  · exact exists_490 ho
  · exact exists_491 ho
  · exact exists_492 ho
  · exact exists_493 ho
  · exact exists_494 ho
  · exact exists_495 ho
  · exact exists_496 ho
private theorem exists_block_497_516 (n : ℕ) (hlo : 497 ≤ n) (hhi : n ≤ 516) (ho : Odd n) :
    ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = n := by
  interval_cases n
  · exact exists_497 ho
  · exact exists_498 ho
  · exact exists_499 ho
  · exact exists_500 ho
  · exact exists_501 ho
  · exact exists_502 ho
  · exact exists_503 ho
  · exact exists_504 ho
  · exact exists_505 ho
  · exact exists_506 ho
  · exact exists_507 ho
  · exact exists_508 ho
  · exact exists_509 ho
  · exact exists_510 ho
  · exact exists_511 ho
  · exact exists_512 ho
  · exact exists_513 ho
  · exact exists_514 ho
  · exact exists_515 ho
  · exact exists_516 ho

private theorem exists_of_range (n : ℕ) (hn : 216 < n) (hN : n ≤ 516) (ho : Odd n) :
    ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = n := by
  rcases Nat.lt_or_ge n 237 with h237 | h237
  · exact exists_block_217_236 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h237) ho
  rcases Nat.lt_or_ge n 257 with h257 | h257
  · exact exists_block_237_256 n h237 (Nat.lt_succ_iff.mp h257) ho
  rcases Nat.lt_or_ge n 277 with h277 | h277
  · exact exists_block_257_276 n h257 (Nat.lt_succ_iff.mp h277) ho
  rcases Nat.lt_or_ge n 297 with h297 | h297
  · exact exists_block_277_296 n h277 (Nat.lt_succ_iff.mp h297) ho
  rcases Nat.lt_or_ge n 317 with h317 | h317
  · exact exists_block_297_316 n h297 (Nat.lt_succ_iff.mp h317) ho
  rcases Nat.lt_or_ge n 337 with h337 | h337
  · exact exists_block_317_336 n h317 (Nat.lt_succ_iff.mp h337) ho
  rcases Nat.lt_or_ge n 357 with h357 | h357
  · exact exists_block_337_356 n h337 (Nat.lt_succ_iff.mp h357) ho
  rcases Nat.lt_or_ge n 377 with h377 | h377
  · exact exists_block_357_376 n h357 (Nat.lt_succ_iff.mp h377) ho
  rcases Nat.lt_or_ge n 397 with h397 | h397
  · exact exists_block_377_396 n h377 (Nat.lt_succ_iff.mp h397) ho
  rcases Nat.lt_or_ge n 417 with h417 | h417
  · exact exists_block_397_416 n h397 (Nat.lt_succ_iff.mp h417) ho
  rcases Nat.lt_or_ge n 437 with h437 | h437
  · exact exists_block_417_436 n h417 (Nat.lt_succ_iff.mp h437) ho
  rcases Nat.lt_or_ge n 457 with h457 | h457
  · exact exists_block_437_456 n h437 (Nat.lt_succ_iff.mp h457) ho
  rcases Nat.lt_or_ge n 477 with h477 | h477
  · exact exists_block_457_476 n h457 (Nat.lt_succ_iff.mp h477) ho
  rcases Nat.lt_or_ge n 497 with h497 | h497
  · exact exists_block_477_496 n h477 (Nat.lt_succ_iff.mp h497) ho
  exact exists_block_497_516 n h497 hN ho

def H1 : Prop :=
  ∀ n : ℕ, 216 < n → n ≤ 516 → Odd n → ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = n

def H2 : Prop :=
  ∀ n : ℕ, 516 < n → Odd n → ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = n

theorem H1_holds : H1 := by
  intro n hn hN ho
  exact exists_of_range n hn hN ho

theorem main : H1 → H2 → OMA.R_oeis_a132399_R2.H2 := by
  intro h1 h2 n hn ho
  rcases Nat.lt_or_ge 516 n with h | h
  · exact h2 n h ho
  · exact h1 n hn h ho

end OMA.R_oeis_a132399_R2_H2_R1
