import OMAReductions.R_oeis_a281980_R1
import Mathlib

/-
  Every n with 250 < n ≤ 400 is a sum of two squares and a term x^4+y^2 with
  x^2+24y a square. The leftover is the same claim for every n > 400.
-/

namespace OMA.R_oeis_a281980_R1_H2_R1

open OMA.S_oeis_a281980

private theorem exists_251 :
    ∃ a b t : ℕ, IsTerm t ∧ 251 = a ^ 2 + b ^ 2 + t := by
  refine ⟨5, 15, 1, ⟨1, 0, by decide, ⟨1, by decide⟩⟩, by decide⟩
private theorem exists_252 :
    ∃ a b t : ℕ, IsTerm t ∧ 252 = a ^ 2 + b ^ 2 + t := by
  refine ⟨5, 15, 2, ⟨1, 1, by decide, ⟨5, by decide⟩⟩, by decide⟩
private theorem exists_253 :
    ∃ a b t : ℕ, IsTerm t ∧ 253 = a ^ 2 + b ^ 2 + t := by
  refine ⟨5, 14, 32, ⟨2, 4, by decide, ⟨10, by decide⟩⟩, by decide⟩
private theorem exists_254 :
    ∃ a b t : ℕ, IsTerm t ∧ 254 = a ^ 2 + b ^ 2 + t := by
  refine ⟨7, 13, 36, ⟨0, 6, by decide, ⟨12, by decide⟩⟩, by decide⟩
private theorem exists_255 :
    ∃ a b t : ℕ, IsTerm t ∧ 255 = a ^ 2 + b ^ 2 + t := by
  refine ⟨5, 15, 5, ⟨1, 2, by decide, ⟨7, by decide⟩⟩, by decide⟩
private theorem exists_256 :
    ∃ a b t : ℕ, IsTerm t ∧ 256 = a ^ 2 + b ^ 2 + t := by
  refine ⟨0, 16, 0, ⟨0, 0, by decide, ⟨0, by decide⟩⟩, by decide⟩
private theorem exists_257 :
    ∃ a b t : ℕ, IsTerm t ∧ 257 = a ^ 2 + b ^ 2 + t := by
  refine ⟨1, 16, 0, ⟨0, 0, by decide, ⟨0, by decide⟩⟩, by decide⟩
private theorem exists_258 :
    ∃ a b t : ℕ, IsTerm t ∧ 258 = a ^ 2 + b ^ 2 + t := by
  refine ⟨1, 16, 1, ⟨1, 0, by decide, ⟨1, by decide⟩⟩, by decide⟩
private theorem exists_259 :
    ∃ a b t : ℕ, IsTerm t ∧ 259 = a ^ 2 + b ^ 2 + t := by
  refine ⟨1, 16, 2, ⟨1, 1, by decide, ⟨5, by decide⟩⟩, by decide⟩
private theorem exists_260 :
    ∃ a b t : ℕ, IsTerm t ∧ 260 = a ^ 2 + b ^ 2 + t := by
  refine ⟨2, 16, 0, ⟨0, 0, by decide, ⟨0, by decide⟩⟩, by decide⟩
private theorem exists_261 :
    ∃ a b t : ℕ, IsTerm t ∧ 261 = a ^ 2 + b ^ 2 + t := by
  refine ⟨6, 15, 0, ⟨0, 0, by decide, ⟨0, by decide⟩⟩, by decide⟩
private theorem exists_262 :
    ∃ a b t : ℕ, IsTerm t ∧ 262 = a ^ 2 + b ^ 2 + t := by
  refine ⟨1, 15, 36, ⟨0, 6, by decide, ⟨12, by decide⟩⟩, by decide⟩
private theorem exists_263 :
    ∃ a b t : ℕ, IsTerm t ∧ 263 = a ^ 2 + b ^ 2 + t := by
  refine ⟨6, 15, 2, ⟨1, 1, by decide, ⟨5, by decide⟩⟩, by decide⟩
private theorem exists_264 :
    ∃ a b t : ℕ, IsTerm t ∧ 264 = a ^ 2 + b ^ 2 + t := by
  refine ⟨6, 14, 32, ⟨2, 4, by decide, ⟨10, by decide⟩⟩, by decide⟩
private theorem exists_265 :
    ∃ a b t : ℕ, IsTerm t ∧ 265 = a ^ 2 + b ^ 2 + t := by
  refine ⟨3, 16, 0, ⟨0, 0, by decide, ⟨0, by decide⟩⟩, by decide⟩
private theorem exists_266 :
    ∃ a b t : ℕ, IsTerm t ∧ 266 = a ^ 2 + b ^ 2 + t := by
  refine ⟨3, 16, 1, ⟨1, 0, by decide, ⟨1, by decide⟩⟩, by decide⟩
private theorem exists_267 :
    ∃ a b t : ℕ, IsTerm t ∧ 267 = a ^ 2 + b ^ 2 + t := by
  refine ⟨3, 16, 2, ⟨1, 1, by decide, ⟨5, by decide⟩⟩, by decide⟩
private theorem exists_268 :
    ∃ a b t : ℕ, IsTerm t ∧ 268 = a ^ 2 + b ^ 2 + t := by
  refine ⟨6, 14, 36, ⟨0, 6, by decide, ⟨12, by decide⟩⟩, by decide⟩
private theorem exists_269 :
    ∃ a b t : ℕ, IsTerm t ∧ 269 = a ^ 2 + b ^ 2 + t := by
  refine ⟨10, 13, 0, ⟨0, 0, by decide, ⟨0, by decide⟩⟩, by decide⟩
private theorem exists_270 :
    ∃ a b t : ℕ, IsTerm t ∧ 270 = a ^ 2 + b ^ 2 + t := by
  refine ⟨3, 15, 36, ⟨0, 6, by decide, ⟨12, by decide⟩⟩, by decide⟩
private theorem exists_271 :
    ∃ a b t : ℕ, IsTerm t ∧ 271 = a ^ 2 + b ^ 2 + t := by
  refine ⟨10, 13, 2, ⟨1, 1, by decide, ⟨5, by decide⟩⟩, by decide⟩
private theorem exists_272 :
    ∃ a b t : ℕ, IsTerm t ∧ 272 = a ^ 2 + b ^ 2 + t := by
  refine ⟨4, 16, 0, ⟨0, 0, by decide, ⟨0, by decide⟩⟩, by decide⟩
private theorem exists_273 :
    ∃ a b t : ℕ, IsTerm t ∧ 273 = a ^ 2 + b ^ 2 + t := by
  refine ⟨4, 16, 1, ⟨1, 0, by decide, ⟨1, by decide⟩⟩, by decide⟩
private theorem exists_274 :
    ∃ a b t : ℕ, IsTerm t ∧ 274 = a ^ 2 + b ^ 2 + t := by
  refine ⟨7, 15, 0, ⟨0, 0, by decide, ⟨0, by decide⟩⟩, by decide⟩
private theorem exists_275 :
    ∃ a b t : ℕ, IsTerm t ∧ 275 = a ^ 2 + b ^ 2 + t := by
  refine ⟨7, 15, 1, ⟨1, 0, by decide, ⟨1, by decide⟩⟩, by decide⟩
private theorem exists_276 :
    ∃ a b t : ℕ, IsTerm t ∧ 276 = a ^ 2 + b ^ 2 + t := by
  refine ⟨7, 15, 2, ⟨1, 1, by decide, ⟨5, by decide⟩⟩, by decide⟩
private theorem exists_277 :
    ∃ a b t : ℕ, IsTerm t ∧ 277 = a ^ 2 + b ^ 2 + t := by
  refine ⟨9, 14, 0, ⟨0, 0, by decide, ⟨0, by decide⟩⟩, by decide⟩
private theorem exists_278 :
    ∃ a b t : ℕ, IsTerm t ∧ 278 = a ^ 2 + b ^ 2 + t := by
  refine ⟨11, 11, 36, ⟨0, 6, by decide, ⟨12, by decide⟩⟩, by decide⟩
private theorem exists_279 :
    ∃ a b t : ℕ, IsTerm t ∧ 279 = a ^ 2 + b ^ 2 + t := by
  refine ⟨9, 14, 2, ⟨1, 1, by decide, ⟨5, by decide⟩⟩, by decide⟩
private theorem exists_280 :
    ∃ a b t : ℕ, IsTerm t ∧ 280 = a ^ 2 + b ^ 2 + t := by
  refine ⟨10, 12, 36, ⟨0, 6, by decide, ⟨12, by decide⟩⟩, by decide⟩
private theorem exists_281 :
    ∃ a b t : ℕ, IsTerm t ∧ 281 = a ^ 2 + b ^ 2 + t := by
  refine ⟨5, 16, 0, ⟨0, 0, by decide, ⟨0, by decide⟩⟩, by decide⟩
private theorem exists_282 :
    ∃ a b t : ℕ, IsTerm t ∧ 282 = a ^ 2 + b ^ 2 + t := by
  refine ⟨5, 16, 1, ⟨1, 0, by decide, ⟨1, by decide⟩⟩, by decide⟩
private theorem exists_283 :
    ∃ a b t : ℕ, IsTerm t ∧ 283 = a ^ 2 + b ^ 2 + t := by
  refine ⟨5, 16, 2, ⟨1, 1, by decide, ⟨5, by decide⟩⟩, by decide⟩
private theorem exists_284 :
    ∃ a b t : ℕ, IsTerm t ∧ 284 = a ^ 2 + b ^ 2 + t := by
  refine ⟨3, 15, 50, ⟨1, 7, by decide, ⟨13, by decide⟩⟩, by decide⟩
private theorem exists_285 :
    ∃ a b t : ℕ, IsTerm t ∧ 285 = a ^ 2 + b ^ 2 + t := by
  refine ⟨10, 13, 16, ⟨2, 0, by decide, ⟨2, by decide⟩⟩, by decide⟩
private theorem exists_286 :
    ∃ a b t : ℕ, IsTerm t ∧ 286 = a ^ 2 + b ^ 2 + t := by
  refine ⟨5, 15, 36, ⟨0, 6, by decide, ⟨12, by decide⟩⟩, by decide⟩
private theorem exists_287 :
    ∃ a b t : ℕ, IsTerm t ∧ 287 = a ^ 2 + b ^ 2 + t := by
  refine ⟨6, 15, 26, ⟨1, 5, by decide, ⟨11, by decide⟩⟩, by decide⟩
private theorem exists_288 :
    ∃ a b t : ℕ, IsTerm t ∧ 288 = a ^ 2 + b ^ 2 + t := by
  refine ⟨12, 12, 0, ⟨0, 0, by decide, ⟨0, by decide⟩⟩, by decide⟩
private theorem exists_289 :
    ∃ a b t : ℕ, IsTerm t ∧ 289 = a ^ 2 + b ^ 2 + t := by
  refine ⟨0, 17, 0, ⟨0, 0, by decide, ⟨0, by decide⟩⟩, by decide⟩
private theorem exists_290 :
    ∃ a b t : ℕ, IsTerm t ∧ 290 = a ^ 2 + b ^ 2 + t := by
  refine ⟨1, 17, 0, ⟨0, 0, by decide, ⟨0, by decide⟩⟩, by decide⟩
private theorem exists_291 :
    ∃ a b t : ℕ, IsTerm t ∧ 291 = a ^ 2 + b ^ 2 + t := by
  refine ⟨1, 17, 1, ⟨1, 0, by decide, ⟨1, by decide⟩⟩, by decide⟩
private theorem exists_292 :
    ∃ a b t : ℕ, IsTerm t ∧ 292 = a ^ 2 + b ^ 2 + t := by
  refine ⟨6, 16, 0, ⟨0, 0, by decide, ⟨0, by decide⟩⟩, by decide⟩
private theorem exists_293 :
    ∃ a b t : ℕ, IsTerm t ∧ 293 = a ^ 2 + b ^ 2 + t := by
  refine ⟨2, 17, 0, ⟨0, 0, by decide, ⟨0, by decide⟩⟩, by decide⟩
private theorem exists_294 :
    ∃ a b t : ℕ, IsTerm t ∧ 294 = a ^ 2 + b ^ 2 + t := by
  refine ⟨2, 17, 1, ⟨1, 0, by decide, ⟨1, by decide⟩⟩, by decide⟩
private theorem exists_295 :
    ∃ a b t : ℕ, IsTerm t ∧ 295 = a ^ 2 + b ^ 2 + t := by
  refine ⟨2, 17, 2, ⟨1, 1, by decide, ⟨5, by decide⟩⟩, by decide⟩
private theorem exists_296 :
    ∃ a b t : ℕ, IsTerm t ∧ 296 = a ^ 2 + b ^ 2 + t := by
  refine ⟨10, 14, 0, ⟨0, 0, by decide, ⟨0, by decide⟩⟩, by decide⟩
private theorem exists_297 :
    ∃ a b t : ℕ, IsTerm t ∧ 297 = a ^ 2 + b ^ 2 + t := by
  refine ⟨6, 15, 36, ⟨0, 6, by decide, ⟨12, by decide⟩⟩, by decide⟩
private theorem exists_298 :
    ∃ a b t : ℕ, IsTerm t ∧ 298 = a ^ 2 + b ^ 2 + t := by
  refine ⟨3, 17, 0, ⟨0, 0, by decide, ⟨0, by decide⟩⟩, by decide⟩
private theorem exists_299 :
    ∃ a b t : ℕ, IsTerm t ∧ 299 = a ^ 2 + b ^ 2 + t := by
  refine ⟨3, 17, 1, ⟨1, 0, by decide, ⟨1, by decide⟩⟩, by decide⟩
private theorem exists_300 :
    ∃ a b t : ℕ, IsTerm t ∧ 300 = a ^ 2 + b ^ 2 + t := by
  refine ⟨3, 17, 2, ⟨1, 1, by decide, ⟨5, by decide⟩⟩, by decide⟩
private theorem exists_301 :
    ∃ a b t : ℕ, IsTerm t ∧ 301 = a ^ 2 + b ^ 2 + t := by
  refine ⟨3, 16, 36, ⟨0, 6, by decide, ⟨12, by decide⟩⟩, by decide⟩
private theorem exists_302 :
    ∃ a b t : ℕ, IsTerm t ∧ 302 = a ^ 2 + b ^ 2 + t := by
  refine ⟨6, 11, 145, ⟨1, 12, by decide, ⟨17, by decide⟩⟩, by decide⟩
private theorem exists_303 :
    ∃ a b t : ℕ, IsTerm t ∧ 303 = a ^ 2 + b ^ 2 + t := by
  refine ⟨3, 17, 5, ⟨1, 2, by decide, ⟨7, by decide⟩⟩, by decide⟩
private theorem exists_304 :
    ∃ a b t : ℕ, IsTerm t ∧ 304 = a ^ 2 + b ^ 2 + t := by
  refine ⟨12, 12, 16, ⟨2, 0, by decide, ⟨2, by decide⟩⟩, by decide⟩
private theorem exists_305 :
    ∃ a b t : ℕ, IsTerm t ∧ 305 = a ^ 2 + b ^ 2 + t := by
  refine ⟨4, 17, 0, ⟨0, 0, by decide, ⟨0, by decide⟩⟩, by decide⟩
private theorem exists_306 :
    ∃ a b t : ℕ, IsTerm t ∧ 306 = a ^ 2 + b ^ 2 + t := by
  refine ⟨9, 15, 0, ⟨0, 0, by decide, ⟨0, by decide⟩⟩, by decide⟩
private theorem exists_307 :
    ∃ a b t : ℕ, IsTerm t ∧ 307 = a ^ 2 + b ^ 2 + t := by
  refine ⟨9, 15, 1, ⟨1, 0, by decide, ⟨1, by decide⟩⟩, by decide⟩
private theorem exists_308 :
    ∃ a b t : ℕ, IsTerm t ∧ 308 = a ^ 2 + b ^ 2 + t := by
  refine ⟨4, 16, 36, ⟨0, 6, by decide, ⟨12, by decide⟩⟩, by decide⟩
private theorem exists_309 :
    ∃ a b t : ℕ, IsTerm t ∧ 309 = a ^ 2 + b ^ 2 + t := by
  refine ⟨8, 10, 145, ⟨1, 12, by decide, ⟨17, by decide⟩⟩, by decide⟩
private theorem exists_310 :
    ∃ a b t : ℕ, IsTerm t ∧ 310 = a ^ 2 + b ^ 2 + t := by
  refine ⟨7, 15, 36, ⟨0, 6, by decide, ⟨12, by decide⟩⟩, by decide⟩
private theorem exists_311 :
    ∃ a b t : ℕ, IsTerm t ∧ 311 = a ^ 2 + b ^ 2 + t := by
  refine ⟨9, 15, 5, ⟨1, 2, by decide, ⟨7, by decide⟩⟩, by decide⟩
private theorem exists_312 :
    ∃ a b t : ℕ, IsTerm t ∧ 312 = a ^ 2 + b ^ 2 + t := by
  refine ⟨10, 14, 16, ⟨2, 0, by decide, ⟨2, by decide⟩⟩, by decide⟩
private theorem exists_313 :
    ∃ a b t : ℕ, IsTerm t ∧ 313 = a ^ 2 + b ^ 2 + t := by
  refine ⟨12, 13, 0, ⟨0, 0, by decide, ⟨0, by decide⟩⟩, by decide⟩
private theorem exists_314 :
    ∃ a b t : ℕ, IsTerm t ∧ 314 = a ^ 2 + b ^ 2 + t := by
  refine ⟨5, 17, 0, ⟨0, 0, by decide, ⟨0, by decide⟩⟩, by decide⟩
private theorem exists_315 :
    ∃ a b t : ℕ, IsTerm t ∧ 315 = a ^ 2 + b ^ 2 + t := by
  refine ⟨5, 17, 1, ⟨1, 0, by decide, ⟨1, by decide⟩⟩, by decide⟩
private theorem exists_316 :
    ∃ a b t : ℕ, IsTerm t ∧ 316 = a ^ 2 + b ^ 2 + t := by
  refine ⟨5, 17, 2, ⟨1, 1, by decide, ⟨5, by decide⟩⟩, by decide⟩
private theorem exists_317 :
    ∃ a b t : ℕ, IsTerm t ∧ 317 = a ^ 2 + b ^ 2 + t := by
  refine ⟨11, 14, 0, ⟨0, 0, by decide, ⟨0, by decide⟩⟩, by decide⟩
private theorem exists_318 :
    ∃ a b t : ℕ, IsTerm t ∧ 318 = a ^ 2 + b ^ 2 + t := by
  refine ⟨11, 14, 1, ⟨1, 0, by decide, ⟨1, by decide⟩⟩, by decide⟩
private theorem exists_319 :
    ∃ a b t : ℕ, IsTerm t ∧ 319 = a ^ 2 + b ^ 2 + t := by
  refine ⟨11, 14, 2, ⟨1, 1, by decide, ⟨5, by decide⟩⟩, by decide⟩
private theorem exists_320 :
    ∃ a b t : ℕ, IsTerm t ∧ 320 = a ^ 2 + b ^ 2 + t := by
  refine ⟨8, 16, 0, ⟨0, 0, by decide, ⟨0, by decide⟩⟩, by decide⟩
private theorem exists_321 :
    ∃ a b t : ℕ, IsTerm t ∧ 321 = a ^ 2 + b ^ 2 + t := by
  refine ⟨8, 16, 1, ⟨1, 0, by decide, ⟨1, by decide⟩⟩, by decide⟩
private theorem exists_322 :
    ∃ a b t : ℕ, IsTerm t ∧ 322 = a ^ 2 + b ^ 2 + t := by
  refine ⟨8, 16, 2, ⟨1, 1, by decide, ⟨5, by decide⟩⟩, by decide⟩
private theorem exists_323 :
    ∃ a b t : ℕ, IsTerm t ∧ 323 = a ^ 2 + b ^ 2 + t := by
  refine ⟨3, 13, 145, ⟨1, 12, by decide, ⟨17, by decide⟩⟩, by decide⟩
private theorem exists_324 :
    ∃ a b t : ℕ, IsTerm t ∧ 324 = a ^ 2 + b ^ 2 + t := by
  refine ⟨0, 18, 0, ⟨0, 0, by decide, ⟨0, by decide⟩⟩, by decide⟩
private theorem exists_325 :
    ∃ a b t : ℕ, IsTerm t ∧ 325 = a ^ 2 + b ^ 2 + t := by
  refine ⟨1, 18, 0, ⟨0, 0, by decide, ⟨0, by decide⟩⟩, by decide⟩
private theorem exists_326 :
    ∃ a b t : ℕ, IsTerm t ∧ 326 = a ^ 2 + b ^ 2 + t := by
  refine ⟨1, 17, 36, ⟨0, 6, by decide, ⟨12, by decide⟩⟩, by decide⟩
private theorem exists_327 :
    ∃ a b t : ℕ, IsTerm t ∧ 327 = a ^ 2 + b ^ 2 + t := by
  refine ⟨1, 18, 2, ⟨1, 1, by decide, ⟨5, by decide⟩⟩, by decide⟩
private theorem exists_328 :
    ∃ a b t : ℕ, IsTerm t ∧ 328 = a ^ 2 + b ^ 2 + t := by
  refine ⟨2, 18, 0, ⟨0, 0, by decide, ⟨0, by decide⟩⟩, by decide⟩
private theorem exists_329 :
    ∃ a b t : ℕ, IsTerm t ∧ 329 = a ^ 2 + b ^ 2 + t := by
  refine ⟨2, 17, 36, ⟨0, 6, by decide, ⟨12, by decide⟩⟩, by decide⟩
private theorem exists_330 :
    ∃ a b t : ℕ, IsTerm t ∧ 330 = a ^ 2 + b ^ 2 + t := by
  refine ⟨2, 18, 2, ⟨1, 1, by decide, ⟨5, by decide⟩⟩, by decide⟩
private theorem exists_331 :
    ∃ a b t : ℕ, IsTerm t ∧ 331 = a ^ 2 + b ^ 2 + t := by
  refine ⟨4, 17, 26, ⟨1, 5, by decide, ⟨11, by decide⟩⟩, by decide⟩
private theorem exists_332 :
    ∃ a b t : ℕ, IsTerm t ∧ 332 = a ^ 2 + b ^ 2 + t := by
  refine ⟨10, 14, 36, ⟨0, 6, by decide, ⟨12, by decide⟩⟩, by decide⟩
private theorem exists_333 :
    ∃ a b t : ℕ, IsTerm t ∧ 333 = a ^ 2 + b ^ 2 + t := by
  refine ⟨3, 18, 0, ⟨0, 0, by decide, ⟨0, by decide⟩⟩, by decide⟩
private theorem exists_334 :
    ∃ a b t : ℕ, IsTerm t ∧ 334 = a ^ 2 + b ^ 2 + t := by
  refine ⟨3, 17, 36, ⟨0, 6, by decide, ⟨12, by decide⟩⟩, by decide⟩
private theorem exists_335 :
    ∃ a b t : ℕ, IsTerm t ∧ 335 = a ^ 2 + b ^ 2 + t := by
  refine ⟨3, 18, 2, ⟨1, 1, by decide, ⟨5, by decide⟩⟩, by decide⟩
private theorem exists_336 :
    ∃ a b t : ℕ, IsTerm t ∧ 336 = a ^ 2 + b ^ 2 + t := by
  refine ⟨8, 16, 16, ⟨2, 0, by decide, ⟨2, by decide⟩⟩, by decide⟩
private theorem exists_337 :
    ∃ a b t : ℕ, IsTerm t ∧ 337 = a ^ 2 + b ^ 2 + t := by
  refine ⟨9, 16, 0, ⟨0, 0, by decide, ⟨0, by decide⟩⟩, by decide⟩
private theorem exists_338 :
    ∃ a b t : ℕ, IsTerm t ∧ 338 = a ^ 2 + b ^ 2 + t := by
  refine ⟨7, 17, 0, ⟨0, 0, by decide, ⟨0, by decide⟩⟩, by decide⟩
private theorem exists_339 :
    ∃ a b t : ℕ, IsTerm t ∧ 339 = a ^ 2 + b ^ 2 + t := by
  refine ⟨7, 17, 1, ⟨1, 0, by decide, ⟨1, by decide⟩⟩, by decide⟩
private theorem exists_340 :
    ∃ a b t : ℕ, IsTerm t ∧ 340 = a ^ 2 + b ^ 2 + t := by
  refine ⟨4, 18, 0, ⟨0, 0, by decide, ⟨0, by decide⟩⟩, by decide⟩
private theorem exists_341 :
    ∃ a b t : ℕ, IsTerm t ∧ 341 = a ^ 2 + b ^ 2 + t := by
  refine ⟨4, 17, 36, ⟨0, 6, by decide, ⟨12, by decide⟩⟩, by decide⟩
private theorem exists_342 :
    ∃ a b t : ℕ, IsTerm t ∧ 342 = a ^ 2 + b ^ 2 + t := by
  refine ⟨9, 15, 36, ⟨0, 6, by decide, ⟨12, by decide⟩⟩, by decide⟩
private theorem exists_343 :
    ∃ a b t : ℕ, IsTerm t ∧ 343 = a ^ 2 + b ^ 2 + t := by
  refine ⟨7, 17, 5, ⟨1, 2, by decide, ⟨7, by decide⟩⟩, by decide⟩
private theorem exists_344 :
    ∃ a b t : ℕ, IsTerm t ∧ 344 = a ^ 2 + b ^ 2 + t := by
  refine ⟨2, 18, 16, ⟨2, 0, by decide, ⟨2, by decide⟩⟩, by decide⟩
private theorem exists_345 :
    ∃ a b t : ℕ, IsTerm t ∧ 345 = a ^ 2 + b ^ 2 + t := by
  refine ⟨4, 18, 5, ⟨1, 2, by decide, ⟨7, by decide⟩⟩, by decide⟩
private theorem exists_346 :
    ∃ a b t : ℕ, IsTerm t ∧ 346 = a ^ 2 + b ^ 2 + t := by
  refine ⟨11, 15, 0, ⟨0, 0, by decide, ⟨0, by decide⟩⟩, by decide⟩
private theorem exists_347 :
    ∃ a b t : ℕ, IsTerm t ∧ 347 = a ^ 2 + b ^ 2 + t := by
  refine ⟨11, 15, 1, ⟨1, 0, by decide, ⟨1, by decide⟩⟩, by decide⟩
private theorem exists_348 :
    ∃ a b t : ℕ, IsTerm t ∧ 348 = a ^ 2 + b ^ 2 + t := by
  refine ⟨11, 15, 2, ⟨1, 1, by decide, ⟨5, by decide⟩⟩, by decide⟩
private theorem exists_349 :
    ∃ a b t : ℕ, IsTerm t ∧ 349 = a ^ 2 + b ^ 2 + t := by
  refine ⟨5, 18, 0, ⟨0, 0, by decide, ⟨0, by decide⟩⟩, by decide⟩
private theorem exists_350 :
    ∃ a b t : ℕ, IsTerm t ∧ 350 = a ^ 2 + b ^ 2 + t := by
  refine ⟨5, 17, 36, ⟨0, 6, by decide, ⟨12, by decide⟩⟩, by decide⟩
private theorem exists_351 :
    ∃ a b t : ℕ, IsTerm t ∧ 351 = a ^ 2 + b ^ 2 + t := by
  refine ⟨5, 18, 2, ⟨1, 1, by decide, ⟨5, by decide⟩⟩, by decide⟩
private theorem exists_352 :
    ∃ a b t : ℕ, IsTerm t ∧ 352 = a ^ 2 + b ^ 2 + t := by
  refine ⟨8, 16, 32, ⟨2, 4, by decide, ⟨10, by decide⟩⟩, by decide⟩
private theorem exists_353 :
    ∃ a b t : ℕ, IsTerm t ∧ 353 = a ^ 2 + b ^ 2 + t := by
  refine ⟨8, 17, 0, ⟨0, 0, by decide, ⟨0, by decide⟩⟩, by decide⟩
private theorem exists_354 :
    ∃ a b t : ℕ, IsTerm t ∧ 354 = a ^ 2 + b ^ 2 + t := by
  refine ⟨8, 17, 1, ⟨1, 0, by decide, ⟨1, by decide⟩⟩, by decide⟩
private theorem exists_355 :
    ∃ a b t : ℕ, IsTerm t ∧ 355 = a ^ 2 + b ^ 2 + t := by
  refine ⟨8, 17, 2, ⟨1, 1, by decide, ⟨5, by decide⟩⟩, by decide⟩
private theorem exists_356 :
    ∃ a b t : ℕ, IsTerm t ∧ 356 = a ^ 2 + b ^ 2 + t := by
  refine ⟨10, 16, 0, ⟨0, 0, by decide, ⟨0, by decide⟩⟩, by decide⟩
private theorem exists_357 :
    ∃ a b t : ℕ, IsTerm t ∧ 357 = a ^ 2 + b ^ 2 + t := by
  refine ⟨10, 16, 1, ⟨1, 0, by decide, ⟨1, by decide⟩⟩, by decide⟩
private theorem exists_358 :
    ∃ a b t : ℕ, IsTerm t ∧ 358 = a ^ 2 + b ^ 2 + t := by
  refine ⟨10, 16, 2, ⟨1, 1, by decide, ⟨5, by decide⟩⟩, by decide⟩
private theorem exists_359 :
    ∃ a b t : ℕ, IsTerm t ∧ 359 = a ^ 2 + b ^ 2 + t := by
  refine ⟨3, 18, 26, ⟨1, 5, by decide, ⟨11, by decide⟩⟩, by decide⟩
private theorem exists_360 :
    ∃ a b t : ℕ, IsTerm t ∧ 360 = a ^ 2 + b ^ 2 + t := by
  refine ⟨6, 18, 0, ⟨0, 0, by decide, ⟨0, by decide⟩⟩, by decide⟩
private theorem exists_361 :
    ∃ a b t : ℕ, IsTerm t ∧ 361 = a ^ 2 + b ^ 2 + t := by
  refine ⟨0, 19, 0, ⟨0, 0, by decide, ⟨0, by decide⟩⟩, by decide⟩
private theorem exists_362 :
    ∃ a b t : ℕ, IsTerm t ∧ 362 = a ^ 2 + b ^ 2 + t := by
  refine ⟨1, 19, 0, ⟨0, 0, by decide, ⟨0, by decide⟩⟩, by decide⟩
private theorem exists_363 :
    ∃ a b t : ℕ, IsTerm t ∧ 363 = a ^ 2 + b ^ 2 + t := by
  refine ⟨1, 19, 1, ⟨1, 0, by decide, ⟨1, by decide⟩⟩, by decide⟩
private theorem exists_364 :
    ∃ a b t : ℕ, IsTerm t ∧ 364 = a ^ 2 + b ^ 2 + t := by
  refine ⟨2, 18, 36, ⟨0, 6, by decide, ⟨12, by decide⟩⟩, by decide⟩
private theorem exists_365 :
    ∃ a b t : ℕ, IsTerm t ∧ 365 = a ^ 2 + b ^ 2 + t := by
  refine ⟨2, 19, 0, ⟨0, 0, by decide, ⟨0, by decide⟩⟩, by decide⟩
private theorem exists_366 :
    ∃ a b t : ℕ, IsTerm t ∧ 366 = a ^ 2 + b ^ 2 + t := by
  refine ⟨2, 19, 1, ⟨1, 0, by decide, ⟨1, by decide⟩⟩, by decide⟩
private theorem exists_367 :
    ∃ a b t : ℕ, IsTerm t ∧ 367 = a ^ 2 + b ^ 2 + t := by
  refine ⟨2, 19, 2, ⟨1, 1, by decide, ⟨5, by decide⟩⟩, by decide⟩
private theorem exists_368 :
    ∃ a b t : ℕ, IsTerm t ∧ 368 = a ^ 2 + b ^ 2 + t := by
  refine ⟨12, 12, 80, ⟨2, 8, by decide, ⟨14, by decide⟩⟩, by decide⟩
private theorem exists_369 :
    ∃ a b t : ℕ, IsTerm t ∧ 369 = a ^ 2 + b ^ 2 + t := by
  refine ⟨12, 15, 0, ⟨0, 0, by decide, ⟨0, by decide⟩⟩, by decide⟩
private theorem exists_370 :
    ∃ a b t : ℕ, IsTerm t ∧ 370 = a ^ 2 + b ^ 2 + t := by
  refine ⟨3, 19, 0, ⟨0, 0, by decide, ⟨0, by decide⟩⟩, by decide⟩
private theorem exists_371 :
    ∃ a b t : ℕ, IsTerm t ∧ 371 = a ^ 2 + b ^ 2 + t := by
  refine ⟨3, 19, 1, ⟨1, 0, by decide, ⟨1, by decide⟩⟩, by decide⟩
private theorem exists_372 :
    ∃ a b t : ℕ, IsTerm t ∧ 372 = a ^ 2 + b ^ 2 + t := by
  refine ⟨3, 19, 2, ⟨1, 1, by decide, ⟨5, by decide⟩⟩, by decide⟩
private theorem exists_373 :
    ∃ a b t : ℕ, IsTerm t ∧ 373 = a ^ 2 + b ^ 2 + t := by
  refine ⟨7, 18, 0, ⟨0, 0, by decide, ⟨0, by decide⟩⟩, by decide⟩
private theorem exists_374 :
    ∃ a b t : ℕ, IsTerm t ∧ 374 = a ^ 2 + b ^ 2 + t := by
  refine ⟨7, 17, 36, ⟨0, 6, by decide, ⟨12, by decide⟩⟩, by decide⟩
private theorem exists_375 :
    ∃ a b t : ℕ, IsTerm t ∧ 375 = a ^ 2 + b ^ 2 + t := by
  refine ⟨7, 18, 2, ⟨1, 1, by decide, ⟨5, by decide⟩⟩, by decide⟩
private theorem exists_376 :
    ∃ a b t : ℕ, IsTerm t ∧ 376 = a ^ 2 + b ^ 2 + t := by
  refine ⟨4, 18, 36, ⟨0, 6, by decide, ⟨12, by decide⟩⟩, by decide⟩
private theorem exists_377 :
    ∃ a b t : ℕ, IsTerm t ∧ 377 = a ^ 2 + b ^ 2 + t := by
  refine ⟨4, 19, 0, ⟨0, 0, by decide, ⟨0, by decide⟩⟩, by decide⟩
private theorem exists_378 :
    ∃ a b t : ℕ, IsTerm t ∧ 378 = a ^ 2 + b ^ 2 + t := by
  refine ⟨4, 19, 1, ⟨1, 0, by decide, ⟨1, by decide⟩⟩, by decide⟩
private theorem exists_379 :
    ∃ a b t : ℕ, IsTerm t ∧ 379 = a ^ 2 + b ^ 2 + t := by
  refine ⟨4, 19, 2, ⟨1, 1, by decide, ⟨5, by decide⟩⟩, by decide⟩
private theorem exists_380 :
    ∃ a b t : ℕ, IsTerm t ∧ 380 = a ^ 2 + b ^ 2 + t := by
  refine ⟨1, 17, 90, ⟨3, 3, by decide, ⟨9, by decide⟩⟩, by decide⟩
private theorem exists_381 :
    ∃ a b t : ℕ, IsTerm t ∧ 381 = a ^ 2 + b ^ 2 + t := by
  refine ⟨2, 19, 16, ⟨2, 0, by decide, ⟨2, by decide⟩⟩, by decide⟩
private theorem exists_382 :
    ∃ a b t : ℕ, IsTerm t ∧ 382 = a ^ 2 + b ^ 2 + t := by
  refine ⟨11, 15, 36, ⟨0, 6, by decide, ⟨12, by decide⟩⟩, by decide⟩
private theorem exists_383 :
    ∃ a b t : ℕ, IsTerm t ∧ 383 = a ^ 2 + b ^ 2 + t := by
  refine ⟨3, 18, 50, ⟨1, 7, by decide, ⟨13, by decide⟩⟩, by decide⟩
private theorem exists_384 :
    ∃ a b t : ℕ, IsTerm t ∧ 384 = a ^ 2 + b ^ 2 + t := by
  refine ⟨8, 8, 256, ⟨4, 0, by decide, ⟨4, by decide⟩⟩, by decide⟩
private theorem exists_385 :
    ∃ a b t : ℕ, IsTerm t ∧ 385 = a ^ 2 + b ^ 2 + t := by
  refine ⟨5, 18, 36, ⟨0, 6, by decide, ⟨12, by decide⟩⟩, by decide⟩
private theorem exists_386 :
    ∃ a b t : ℕ, IsTerm t ∧ 386 = a ^ 2 + b ^ 2 + t := by
  refine ⟨5, 19, 0, ⟨0, 0, by decide, ⟨0, by decide⟩⟩, by decide⟩
private theorem exists_387 :
    ∃ a b t : ℕ, IsTerm t ∧ 387 = a ^ 2 + b ^ 2 + t := by
  refine ⟨5, 19, 1, ⟨1, 0, by decide, ⟨1, by decide⟩⟩, by decide⟩
private theorem exists_388 :
    ∃ a b t : ℕ, IsTerm t ∧ 388 = a ^ 2 + b ^ 2 + t := by
  refine ⟨8, 18, 0, ⟨0, 0, by decide, ⟨0, by decide⟩⟩, by decide⟩
private theorem exists_389 :
    ∃ a b t : ℕ, IsTerm t ∧ 389 = a ^ 2 + b ^ 2 + t := by
  refine ⟨10, 17, 0, ⟨0, 0, by decide, ⟨0, by decide⟩⟩, by decide⟩
private theorem exists_390 :
    ∃ a b t : ℕ, IsTerm t ∧ 390 = a ^ 2 + b ^ 2 + t := by
  refine ⟨10, 17, 1, ⟨1, 0, by decide, ⟨1, by decide⟩⟩, by decide⟩
private theorem exists_391 :
    ∃ a b t : ℕ, IsTerm t ∧ 391 = a ^ 2 + b ^ 2 + t := by
  refine ⟨10, 17, 2, ⟨1, 1, by decide, ⟨5, by decide⟩⟩, by decide⟩
private theorem exists_392 :
    ∃ a b t : ℕ, IsTerm t ∧ 392 = a ^ 2 + b ^ 2 + t := by
  refine ⟨14, 14, 0, ⟨0, 0, by decide, ⟨0, by decide⟩⟩, by decide⟩
private theorem exists_393 :
    ∃ a b t : ℕ, IsTerm t ∧ 393 = a ^ 2 + b ^ 2 + t := by
  refine ⟨14, 14, 1, ⟨1, 0, by decide, ⟨1, by decide⟩⟩, by decide⟩
private theorem exists_394 :
    ∃ a b t : ℕ, IsTerm t ∧ 394 = a ^ 2 + b ^ 2 + t := by
  refine ⟨13, 15, 0, ⟨0, 0, by decide, ⟨0, by decide⟩⟩, by decide⟩
private theorem exists_395 :
    ∃ a b t : ℕ, IsTerm t ∧ 395 = a ^ 2 + b ^ 2 + t := by
  refine ⟨13, 15, 1, ⟨1, 0, by decide, ⟨1, by decide⟩⟩, by decide⟩
private theorem exists_396 :
    ∃ a b t : ℕ, IsTerm t ∧ 396 = a ^ 2 + b ^ 2 + t := by
  refine ⟨6, 18, 36, ⟨0, 6, by decide, ⟨12, by decide⟩⟩, by decide⟩
private theorem exists_397 :
    ∃ a b t : ℕ, IsTerm t ∧ 397 = a ^ 2 + b ^ 2 + t := by
  refine ⟨6, 19, 0, ⟨0, 0, by decide, ⟨0, by decide⟩⟩, by decide⟩
private theorem exists_398 :
    ∃ a b t : ℕ, IsTerm t ∧ 398 = a ^ 2 + b ^ 2 + t := by
  refine ⟨1, 19, 36, ⟨0, 6, by decide, ⟨12, by decide⟩⟩, by decide⟩
private theorem exists_399 :
    ∃ a b t : ℕ, IsTerm t ∧ 399 = a ^ 2 + b ^ 2 + t := by
  refine ⟨6, 19, 2, ⟨1, 1, by decide, ⟨5, by decide⟩⟩, by decide⟩
private theorem exists_400 :
    ∃ a b t : ℕ, IsTerm t ∧ 400 = a ^ 2 + b ^ 2 + t := by
  refine ⟨0, 20, 0, ⟨0, 0, by decide, ⟨0, by decide⟩⟩, by decide⟩

private theorem exists_block_251_270 (n : ℕ) (hlo : 251 ≤ n) (hhi : n ≤ 270) :
    ∃ a b t : ℕ, OMA.S_oeis_a281980.IsTerm t ∧ n = a ^ 2 + b ^ 2 + t := by
  interval_cases n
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
private theorem exists_block_271_290 (n : ℕ) (hlo : 271 ≤ n) (hhi : n ≤ 290) :
    ∃ a b t : ℕ, OMA.S_oeis_a281980.IsTerm t ∧ n = a ^ 2 + b ^ 2 + t := by
  interval_cases n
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
private theorem exists_block_291_310 (n : ℕ) (hlo : 291 ≤ n) (hhi : n ≤ 310) :
    ∃ a b t : ℕ, OMA.S_oeis_a281980.IsTerm t ∧ n = a ^ 2 + b ^ 2 + t := by
  interval_cases n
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
private theorem exists_block_311_330 (n : ℕ) (hlo : 311 ≤ n) (hhi : n ≤ 330) :
    ∃ a b t : ℕ, OMA.S_oeis_a281980.IsTerm t ∧ n = a ^ 2 + b ^ 2 + t := by
  interval_cases n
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
private theorem exists_block_331_350 (n : ℕ) (hlo : 331 ≤ n) (hhi : n ≤ 350) :
    ∃ a b t : ℕ, OMA.S_oeis_a281980.IsTerm t ∧ n = a ^ 2 + b ^ 2 + t := by
  interval_cases n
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
private theorem exists_block_351_370 (n : ℕ) (hlo : 351 ≤ n) (hhi : n ≤ 370) :
    ∃ a b t : ℕ, OMA.S_oeis_a281980.IsTerm t ∧ n = a ^ 2 + b ^ 2 + t := by
  interval_cases n
  · exact exists_351
  · exact exists_352
  · exact exists_353
  · exact exists_354
  · exact exists_355
  · exact exists_356
  · exact exists_357
  · exact exists_358
  · exact exists_359
  · exact exists_360
  · exact exists_361
  · exact exists_362
  · exact exists_363
  · exact exists_364
  · exact exists_365
  · exact exists_366
  · exact exists_367
  · exact exists_368
  · exact exists_369
  · exact exists_370
private theorem exists_block_371_390 (n : ℕ) (hlo : 371 ≤ n) (hhi : n ≤ 390) :
    ∃ a b t : ℕ, OMA.S_oeis_a281980.IsTerm t ∧ n = a ^ 2 + b ^ 2 + t := by
  interval_cases n
  · exact exists_371
  · exact exists_372
  · exact exists_373
  · exact exists_374
  · exact exists_375
  · exact exists_376
  · exact exists_377
  · exact exists_378
  · exact exists_379
  · exact exists_380
  · exact exists_381
  · exact exists_382
  · exact exists_383
  · exact exists_384
  · exact exists_385
  · exact exists_386
  · exact exists_387
  · exact exists_388
  · exact exists_389
  · exact exists_390
private theorem exists_block_391_400 (n : ℕ) (hlo : 391 ≤ n) (hhi : n ≤ 400) :
    ∃ a b t : ℕ, OMA.S_oeis_a281980.IsTerm t ∧ n = a ^ 2 + b ^ 2 + t := by
  interval_cases n
  · exact exists_391
  · exact exists_392
  · exact exists_393
  · exact exists_394
  · exact exists_395
  · exact exists_396
  · exact exists_397
  · exact exists_398
  · exact exists_399
  · exact exists_400

private theorem exists_of_range (n : ℕ) (hn : 250 < n) (hN : n ≤ 400) :
    ∃ a b t : ℕ, OMA.S_oeis_a281980.IsTerm t ∧ n = a ^ 2 + b ^ 2 + t := by
  have hlo : 251 ≤ n := Nat.succ_le_of_lt hn
  have hhi : n ≤ 400 := hN
  rcases Nat.lt_or_ge n 271 with hcut271 | hcut271
  · exact exists_block_251_270 n hlo (Nat.lt_succ_iff.mp hcut271)
  rcases Nat.lt_or_ge n 291 with hcut291 | hcut291
  · exact exists_block_271_290 n hcut271 (Nat.lt_succ_iff.mp hcut291)
  rcases Nat.lt_or_ge n 311 with hcut311 | hcut311
  · exact exists_block_291_310 n hcut291 (Nat.lt_succ_iff.mp hcut311)
  rcases Nat.lt_or_ge n 331 with hcut331 | hcut331
  · exact exists_block_311_330 n hcut311 (Nat.lt_succ_iff.mp hcut331)
  rcases Nat.lt_or_ge n 351 with hcut351 | hcut351
  · exact exists_block_331_350 n hcut331 (Nat.lt_succ_iff.mp hcut351)
  rcases Nat.lt_or_ge n 371 with hcut371 | hcut371
  · exact exists_block_351_370 n hcut351 (Nat.lt_succ_iff.mp hcut371)
  rcases Nat.lt_or_ge n 391 with hcut391 | hcut391
  · exact exists_block_371_390 n hcut371 (Nat.lt_succ_iff.mp hcut391)
  exact exists_block_391_400 n hcut391 hhi

def H1 : Prop :=
  ∀ n : ℕ, 250 < n → n ≤ 400 → ∃ a b t : ℕ, IsTerm t ∧ n = a ^ 2 + b ^ 2 + t

def H2 : Prop :=
  ∀ n : ℕ, 400 < n → ∃ a b t : ℕ, IsTerm t ∧ n = a ^ 2 + b ^ 2 + t

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a281980_R1.H2 := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 400 n with h | h
  · exact h2 n h
  · exact h1 n hn h

end OMA.R_oeis_a281980_R1_H2_R1

