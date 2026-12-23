import OMAReductions.R_oeis_a065382_R1
import Mathlib

/-
  Every n with 250 < n ≤ 400 has a prime strictly between the n-th and
  (n+1)-st triangular numbers. The leftover is the same claim for every n > 400.
-/

namespace OMA.R_oeis_a065382_R1_H2_R1

private theorem exists_251 :
    ∃ p : ℕ, Nat.Prime p ∧ 251 * (251 + 1) / 2 < p ∧ p ≤ (251 + 1) * (251 + 2) / 2 := by
  refine ⟨31627, by norm_num, by decide, by decide⟩
private theorem exists_252 :
    ∃ p : ℕ, Nat.Prime p ∧ 252 * (252 + 1) / 2 < p ∧ p ≤ (252 + 1) * (252 + 2) / 2 := by
  refine ⟨31883, by norm_num, by decide, by decide⟩
private theorem exists_253 :
    ∃ p : ℕ, Nat.Prime p ∧ 253 * (253 + 1) / 2 < p ∧ p ≤ (253 + 1) * (253 + 2) / 2 := by
  refine ⟨32141, by norm_num, by decide, by decide⟩
private theorem exists_254 :
    ∃ p : ℕ, Nat.Prime p ∧ 254 * (254 + 1) / 2 < p ∧ p ≤ (254 + 1) * (254 + 2) / 2 := by
  refine ⟨32401, by norm_num, by decide, by decide⟩
private theorem exists_255 :
    ∃ p : ℕ, Nat.Prime p ∧ 255 * (255 + 1) / 2 < p ∧ p ≤ (255 + 1) * (255 + 2) / 2 := by
  refine ⟨32647, by norm_num, by decide, by decide⟩
private theorem exists_256 :
    ∃ p : ℕ, Nat.Prime p ∧ 256 * (256 + 1) / 2 < p ∧ p ≤ (256 + 1) * (256 + 2) / 2 := by
  refine ⟨32909, by norm_num, by decide, by decide⟩
private theorem exists_257 :
    ∃ p : ℕ, Nat.Prime p ∧ 257 * (257 + 1) / 2 < p ∧ p ≤ (257 + 1) * (257 + 2) / 2 := by
  refine ⟨33161, by norm_num, by decide, by decide⟩
private theorem exists_258 :
    ∃ p : ℕ, Nat.Prime p ∧ 258 * (258 + 1) / 2 < p ∧ p ≤ (258 + 1) * (258 + 2) / 2 := by
  refine ⟨33413, by norm_num, by decide, by decide⟩
private theorem exists_259 :
    ∃ p : ℕ, Nat.Prime p ∧ 259 * (259 + 1) / 2 < p ∧ p ≤ (259 + 1) * (259 + 2) / 2 := by
  refine ⟨33679, by norm_num, by decide, by decide⟩
private theorem exists_260 :
    ∃ p : ℕ, Nat.Prime p ∧ 260 * (260 + 1) / 2 < p ∧ p ≤ (260 + 1) * (260 + 2) / 2 := by
  refine ⟨33931, by norm_num, by decide, by decide⟩
private theorem exists_261 :
    ∃ p : ℕ, Nat.Prime p ∧ 261 * (261 + 1) / 2 < p ∧ p ≤ (261 + 1) * (261 + 2) / 2 := by
  refine ⟨34211, by norm_num, by decide, by decide⟩
private theorem exists_262 :
    ∃ p : ℕ, Nat.Prime p ∧ 262 * (262 + 1) / 2 < p ∧ p ≤ (262 + 1) * (262 + 2) / 2 := by
  refine ⟨34457, by norm_num, by decide, by decide⟩
private theorem exists_263 :
    ∃ p : ℕ, Nat.Prime p ∧ 263 * (263 + 1) / 2 < p ∧ p ≤ (263 + 1) * (263 + 2) / 2 := by
  refine ⟨34721, by norm_num, by decide, by decide⟩
private theorem exists_264 :
    ∃ p : ℕ, Nat.Prime p ∧ 264 * (264 + 1) / 2 < p ∧ p ≤ (264 + 1) * (264 + 2) / 2 := by
  refine ⟨34981, by norm_num, by decide, by decide⟩
private theorem exists_265 :
    ∃ p : ℕ, Nat.Prime p ∧ 265 * (265 + 1) / 2 < p ∧ p ≤ (265 + 1) * (265 + 2) / 2 := by
  refine ⟨35251, by norm_num, by decide, by decide⟩
private theorem exists_266 :
    ∃ p : ℕ, Nat.Prime p ∧ 266 * (266 + 1) / 2 < p ∧ p ≤ (266 + 1) * (266 + 2) / 2 := by
  refine ⟨35521, by norm_num, by decide, by decide⟩
private theorem exists_267 :
    ∃ p : ℕ, Nat.Prime p ∧ 267 * (267 + 1) / 2 < p ∧ p ≤ (267 + 1) * (267 + 2) / 2 := by
  refine ⟨35797, by norm_num, by decide, by decide⟩
private theorem exists_268 :
    ∃ p : ℕ, Nat.Prime p ∧ 268 * (268 + 1) / 2 < p ∧ p ≤ (268 + 1) * (268 + 2) / 2 := by
  refine ⟨36061, by norm_num, by decide, by decide⟩
private theorem exists_269 :
    ∃ p : ℕ, Nat.Prime p ∧ 269 * (269 + 1) / 2 < p ∧ p ≤ (269 + 1) * (269 + 2) / 2 := by
  refine ⟨36319, by norm_num, by decide, by decide⟩
private theorem exists_270 :
    ∃ p : ℕ, Nat.Prime p ∧ 270 * (270 + 1) / 2 < p ∧ p ≤ (270 + 1) * (270 + 2) / 2 := by
  refine ⟨36587, by norm_num, by decide, by decide⟩
private theorem exists_271 :
    ∃ p : ℕ, Nat.Prime p ∧ 271 * (271 + 1) / 2 < p ∧ p ≤ (271 + 1) * (271 + 2) / 2 := by
  refine ⟨36857, by norm_num, by decide, by decide⟩
private theorem exists_272 :
    ∃ p : ℕ, Nat.Prime p ∧ 272 * (272 + 1) / 2 < p ∧ p ≤ (272 + 1) * (272 + 2) / 2 := by
  refine ⟨37139, by norm_num, by decide, by decide⟩
private theorem exists_273 :
    ∃ p : ℕ, Nat.Prime p ∧ 273 * (273 + 1) / 2 < p ∧ p ≤ (273 + 1) * (273 + 2) / 2 := by
  refine ⟨37409, by norm_num, by decide, by decide⟩
private theorem exists_274 :
    ∃ p : ℕ, Nat.Prime p ∧ 274 * (274 + 1) / 2 < p ∧ p ≤ (274 + 1) * (274 + 2) / 2 := by
  refine ⟨37691, by norm_num, by decide, by decide⟩
private theorem exists_275 :
    ∃ p : ℕ, Nat.Prime p ∧ 275 * (275 + 1) / 2 < p ∧ p ≤ (275 + 1) * (275 + 2) / 2 := by
  refine ⟨37951, by norm_num, by decide, by decide⟩
private theorem exists_276 :
    ∃ p : ℕ, Nat.Prime p ∧ 276 * (276 + 1) / 2 < p ∧ p ≤ (276 + 1) * (276 + 2) / 2 := by
  refine ⟨38231, by norm_num, by decide, by decide⟩
private theorem exists_277 :
    ∃ p : ℕ, Nat.Prime p ∧ 277 * (277 + 1) / 2 < p ∧ p ≤ (277 + 1) * (277 + 2) / 2 := by
  refine ⟨38543, by norm_num, by decide, by decide⟩
private theorem exists_278 :
    ∃ p : ℕ, Nat.Prime p ∧ 278 * (278 + 1) / 2 < p ∧ p ≤ (278 + 1) * (278 + 2) / 2 := by
  refine ⟨38783, by norm_num, by decide, by decide⟩
private theorem exists_279 :
    ∃ p : ℕ, Nat.Prime p ∧ 279 * (279 + 1) / 2 < p ∧ p ≤ (279 + 1) * (279 + 2) / 2 := by
  refine ⟨39079, by norm_num, by decide, by decide⟩
private theorem exists_280 :
    ∃ p : ℕ, Nat.Prime p ∧ 280 * (280 + 1) / 2 < p ∧ p ≤ (280 + 1) * (280 + 2) / 2 := by
  refine ⟨39341, by norm_num, by decide, by decide⟩
private theorem exists_281 :
    ∃ p : ℕ, Nat.Prime p ∧ 281 * (281 + 1) / 2 < p ∧ p ≤ (281 + 1) * (281 + 2) / 2 := by
  refine ⟨39623, by norm_num, by decide, by decide⟩
private theorem exists_282 :
    ∃ p : ℕ, Nat.Prime p ∧ 282 * (282 + 1) / 2 < p ∧ p ≤ (282 + 1) * (282 + 2) / 2 := by
  refine ⟨39929, by norm_num, by decide, by decide⟩
private theorem exists_283 :
    ∃ p : ℕ, Nat.Prime p ∧ 283 * (283 + 1) / 2 < p ∧ p ≤ (283 + 1) * (283 + 2) / 2 := by
  refine ⟨40189, by norm_num, by decide, by decide⟩
private theorem exists_284 :
    ∃ p : ℕ, Nat.Prime p ∧ 284 * (284 + 1) / 2 < p ∧ p ≤ (284 + 1) * (284 + 2) / 2 := by
  refine ⟨40471, by norm_num, by decide, by decide⟩
private theorem exists_285 :
    ∃ p : ℕ, Nat.Prime p ∧ 285 * (285 + 1) / 2 < p ∧ p ≤ (285 + 1) * (285 + 2) / 2 := by
  refine ⟨40759, by norm_num, by decide, by decide⟩
private theorem exists_286 :
    ∃ p : ℕ, Nat.Prime p ∧ 286 * (286 + 1) / 2 < p ∧ p ≤ (286 + 1) * (286 + 2) / 2 := by
  refine ⟨41047, by norm_num, by decide, by decide⟩
private theorem exists_287 :
    ∃ p : ℕ, Nat.Prime p ∧ 287 * (287 + 1) / 2 < p ∧ p ≤ (287 + 1) * (287 + 2) / 2 := by
  refine ⟨41333, by norm_num, by decide, by decide⟩
private theorem exists_288 :
    ∃ p : ℕ, Nat.Prime p ∧ 288 * (288 + 1) / 2 < p ∧ p ≤ (288 + 1) * (288 + 2) / 2 := by
  refine ⟨41617, by norm_num, by decide, by decide⟩
private theorem exists_289 :
    ∃ p : ℕ, Nat.Prime p ∧ 289 * (289 + 1) / 2 < p ∧ p ≤ (289 + 1) * (289 + 2) / 2 := by
  refine ⟨41911, by norm_num, by decide, by decide⟩
private theorem exists_290 :
    ∃ p : ℕ, Nat.Prime p ∧ 290 * (290 + 1) / 2 < p ∧ p ≤ (290 + 1) * (290 + 2) / 2 := by
  refine ⟨42197, by norm_num, by decide, by decide⟩
private theorem exists_291 :
    ∃ p : ℕ, Nat.Prime p ∧ 291 * (291 + 1) / 2 < p ∧ p ≤ (291 + 1) * (291 + 2) / 2 := by
  refine ⟨42487, by norm_num, by decide, by decide⟩
private theorem exists_292 :
    ∃ p : ℕ, Nat.Prime p ∧ 292 * (292 + 1) / 2 < p ∧ p ≤ (292 + 1) * (292 + 2) / 2 := by
  refine ⟨42787, by norm_num, by decide, by decide⟩
private theorem exists_293 :
    ∃ p : ℕ, Nat.Prime p ∧ 293 * (293 + 1) / 2 < p ∧ p ≤ (293 + 1) * (293 + 2) / 2 := by
  refine ⟨43093, by norm_num, by decide, by decide⟩
private theorem exists_294 :
    ∃ p : ℕ, Nat.Prime p ∧ 294 * (294 + 1) / 2 < p ∧ p ≤ (294 + 1) * (294 + 2) / 2 := by
  refine ⟨43391, by norm_num, by decide, by decide⟩
private theorem exists_295 :
    ∃ p : ℕ, Nat.Prime p ∧ 295 * (295 + 1) / 2 < p ∧ p ≤ (295 + 1) * (295 + 2) / 2 := by
  refine ⟨43661, by norm_num, by decide, by decide⟩
private theorem exists_296 :
    ∃ p : ℕ, Nat.Prime p ∧ 296 * (296 + 1) / 2 < p ∧ p ≤ (296 + 1) * (296 + 2) / 2 := by
  refine ⟨43961, by norm_num, by decide, by decide⟩
private theorem exists_297 :
    ∃ p : ℕ, Nat.Prime p ∧ 297 * (297 + 1) / 2 < p ∧ p ≤ (297 + 1) * (297 + 2) / 2 := by
  refine ⟨44257, by norm_num, by decide, by decide⟩
private theorem exists_298 :
    ∃ p : ℕ, Nat.Prime p ∧ 298 * (298 + 1) / 2 < p ∧ p ≤ (298 + 1) * (298 + 2) / 2 := by
  refine ⟨44563, by norm_num, by decide, by decide⟩
private theorem exists_299 :
    ∃ p : ℕ, Nat.Prime p ∧ 299 * (299 + 1) / 2 < p ∧ p ≤ (299 + 1) * (299 + 2) / 2 := by
  refine ⟨44851, by norm_num, by decide, by decide⟩
private theorem exists_300 :
    ∃ p : ℕ, Nat.Prime p ∧ 300 * (300 + 1) / 2 < p ∧ p ≤ (300 + 1) * (300 + 2) / 2 := by
  refine ⟨45161, by norm_num, by decide, by decide⟩
private theorem exists_301 :
    ∃ p : ℕ, Nat.Prime p ∧ 301 * (301 + 1) / 2 < p ∧ p ≤ (301 + 1) * (301 + 2) / 2 := by
  refine ⟨45481, by norm_num, by decide, by decide⟩
private theorem exists_302 :
    ∃ p : ℕ, Nat.Prime p ∧ 302 * (302 + 1) / 2 < p ∧ p ≤ (302 + 1) * (302 + 2) / 2 := by
  refine ⟨45757, by norm_num, by decide, by decide⟩
private theorem exists_303 :
    ∃ p : ℕ, Nat.Prime p ∧ 303 * (303 + 1) / 2 < p ∧ p ≤ (303 + 1) * (303 + 2) / 2 := by
  refine ⟨46061, by norm_num, by decide, by decide⟩
private theorem exists_304 :
    ∃ p : ℕ, Nat.Prime p ∧ 304 * (304 + 1) / 2 < p ∧ p ≤ (304 + 1) * (304 + 2) / 2 := by
  refine ⟨46381, by norm_num, by decide, by decide⟩
private theorem exists_305 :
    ∃ p : ℕ, Nat.Prime p ∧ 305 * (305 + 1) / 2 < p ∧ p ≤ (305 + 1) * (305 + 2) / 2 := by
  refine ⟨46679, by norm_num, by decide, by decide⟩
private theorem exists_306 :
    ∃ p : ℕ, Nat.Prime p ∧ 306 * (306 + 1) / 2 < p ∧ p ≤ (306 + 1) * (306 + 2) / 2 := by
  refine ⟨46993, by norm_num, by decide, by decide⟩
private theorem exists_307 :
    ∃ p : ℕ, Nat.Prime p ∧ 307 * (307 + 1) / 2 < p ∧ p ≤ (307 + 1) * (307 + 2) / 2 := by
  refine ⟨47279, by norm_num, by decide, by decide⟩
private theorem exists_308 :
    ∃ p : ℕ, Nat.Prime p ∧ 308 * (308 + 1) / 2 < p ∧ p ≤ (308 + 1) * (308 + 2) / 2 := by
  refine ⟨47591, by norm_num, by decide, by decide⟩
private theorem exists_309 :
    ∃ p : ℕ, Nat.Prime p ∧ 309 * (309 + 1) / 2 < p ∧ p ≤ (309 + 1) * (309 + 2) / 2 := by
  refine ⟨47903, by norm_num, by decide, by decide⟩
private theorem exists_310 :
    ∃ p : ℕ, Nat.Prime p ∧ 310 * (310 + 1) / 2 < p ∧ p ≤ (310 + 1) * (310 + 2) / 2 := by
  refine ⟨48221, by norm_num, by decide, by decide⟩
private theorem exists_311 :
    ∃ p : ℕ, Nat.Prime p ∧ 311 * (311 + 1) / 2 < p ∧ p ≤ (311 + 1) * (311 + 2) / 2 := by
  refine ⟨48523, by norm_num, by decide, by decide⟩
private theorem exists_312 :
    ∃ p : ℕ, Nat.Prime p ∧ 312 * (312 + 1) / 2 < p ∧ p ≤ (312 + 1) * (312 + 2) / 2 := by
  refine ⟨48847, by norm_num, by decide, by decide⟩
private theorem exists_313 :
    ∃ p : ℕ, Nat.Prime p ∧ 313 * (313 + 1) / 2 < p ∧ p ≤ (313 + 1) * (313 + 2) / 2 := by
  refine ⟨49157, by norm_num, by decide, by decide⟩
private theorem exists_314 :
    ∃ p : ℕ, Nat.Prime p ∧ 314 * (314 + 1) / 2 < p ∧ p ≤ (314 + 1) * (314 + 2) / 2 := by
  refine ⟨49459, by norm_num, by decide, by decide⟩
private theorem exists_315 :
    ∃ p : ℕ, Nat.Prime p ∧ 315 * (315 + 1) / 2 < p ∧ p ≤ (315 + 1) * (315 + 2) / 2 := by
  refine ⟨49783, by norm_num, by decide, by decide⟩
private theorem exists_316 :
    ∃ p : ℕ, Nat.Prime p ∧ 316 * (316 + 1) / 2 < p ∧ p ≤ (316 + 1) * (316 + 2) / 2 := by
  refine ⟨50087, by norm_num, by decide, by decide⟩
private theorem exists_317 :
    ∃ p : ℕ, Nat.Prime p ∧ 317 * (317 + 1) / 2 < p ∧ p ≤ (317 + 1) * (317 + 2) / 2 := by
  refine ⟨50411, by norm_num, by decide, by decide⟩
private theorem exists_318 :
    ∃ p : ℕ, Nat.Prime p ∧ 318 * (318 + 1) / 2 < p ∧ p ≤ (318 + 1) * (318 + 2) / 2 := by
  refine ⟨50723, by norm_num, by decide, by decide⟩
private theorem exists_319 :
    ∃ p : ℕ, Nat.Prime p ∧ 319 * (319 + 1) / 2 < p ∧ p ≤ (319 + 1) * (319 + 2) / 2 := by
  refine ⟨51043, by norm_num, by decide, by decide⟩
private theorem exists_320 :
    ∃ p : ℕ, Nat.Prime p ∧ 320 * (320 + 1) / 2 < p ∧ p ≤ (320 + 1) * (320 + 2) / 2 := by
  refine ⟨51361, by norm_num, by decide, by decide⟩
private theorem exists_321 :
    ∃ p : ℕ, Nat.Prime p ∧ 321 * (321 + 1) / 2 < p ∧ p ≤ (321 + 1) * (321 + 2) / 2 := by
  refine ⟨51683, by norm_num, by decide, by decide⟩
private theorem exists_322 :
    ∃ p : ℕ, Nat.Prime p ∧ 322 * (322 + 1) / 2 < p ∧ p ≤ (322 + 1) * (322 + 2) / 2 := by
  refine ⟨52009, by norm_num, by decide, by decide⟩
private theorem exists_323 :
    ∃ p : ℕ, Nat.Prime p ∧ 323 * (323 + 1) / 2 < p ∧ p ≤ (323 + 1) * (323 + 2) / 2 := by
  refine ⟨52361, by norm_num, by decide, by decide⟩
private theorem exists_324 :
    ∃ p : ℕ, Nat.Prime p ∧ 324 * (324 + 1) / 2 < p ∧ p ≤ (324 + 1) * (324 + 2) / 2 := by
  refine ⟨52667, by norm_num, by decide, by decide⟩
private theorem exists_325 :
    ∃ p : ℕ, Nat.Prime p ∧ 325 * (325 + 1) / 2 < p ∧ p ≤ (325 + 1) * (325 + 2) / 2 := by
  refine ⟨52981, by norm_num, by decide, by decide⟩
private theorem exists_326 :
    ∃ p : ℕ, Nat.Prime p ∧ 326 * (326 + 1) / 2 < p ∧ p ≤ (326 + 1) * (326 + 2) / 2 := by
  refine ⟨53309, by norm_num, by decide, by decide⟩
private theorem exists_327 :
    ∃ p : ℕ, Nat.Prime p ∧ 327 * (327 + 1) / 2 < p ∧ p ≤ (327 + 1) * (327 + 2) / 2 := by
  refine ⟨53629, by norm_num, by decide, by decide⟩
private theorem exists_328 :
    ∃ p : ℕ, Nat.Prime p ∧ 328 * (328 + 1) / 2 < p ∧ p ≤ (328 + 1) * (328 + 2) / 2 := by
  refine ⟨53959, by norm_num, by decide, by decide⟩
private theorem exists_329 :
    ∃ p : ℕ, Nat.Prime p ∧ 329 * (329 + 1) / 2 < p ∧ p ≤ (329 + 1) * (329 + 2) / 2 := by
  refine ⟨54287, by norm_num, by decide, by decide⟩
private theorem exists_330 :
    ∃ p : ℕ, Nat.Prime p ∧ 330 * (330 + 1) / 2 < p ∧ p ≤ (330 + 1) * (330 + 2) / 2 := by
  refine ⟨54617, by norm_num, by decide, by decide⟩
private theorem exists_331 :
    ∃ p : ℕ, Nat.Prime p ∧ 331 * (331 + 1) / 2 < p ∧ p ≤ (331 + 1) * (331 + 2) / 2 := by
  refine ⟨54949, by norm_num, by decide, by decide⟩
private theorem exists_332 :
    ∃ p : ℕ, Nat.Prime p ∧ 332 * (332 + 1) / 2 < p ∧ p ≤ (332 + 1) * (332 + 2) / 2 := by
  refine ⟨55291, by norm_num, by decide, by decide⟩
private theorem exists_333 :
    ∃ p : ℕ, Nat.Prime p ∧ 333 * (333 + 1) / 2 < p ∧ p ≤ (333 + 1) * (333 + 2) / 2 := by
  refine ⟨55619, by norm_num, by decide, by decide⟩
private theorem exists_334 :
    ∃ p : ℕ, Nat.Prime p ∧ 334 * (334 + 1) / 2 < p ∧ p ≤ (334 + 1) * (334 + 2) / 2 := by
  refine ⟨55949, by norm_num, by decide, by decide⟩
private theorem exists_335 :
    ∃ p : ℕ, Nat.Prime p ∧ 335 * (335 + 1) / 2 < p ∧ p ≤ (335 + 1) * (335 + 2) / 2 := by
  refine ⟨56299, by norm_num, by decide, by decide⟩
private theorem exists_336 :
    ∃ p : ℕ, Nat.Prime p ∧ 336 * (336 + 1) / 2 < p ∧ p ≤ (336 + 1) * (336 + 2) / 2 := by
  refine ⟨56629, by norm_num, by decide, by decide⟩
private theorem exists_337 :
    ∃ p : ℕ, Nat.Prime p ∧ 337 * (337 + 1) / 2 < p ∧ p ≤ (337 + 1) * (337 + 2) / 2 := by
  refine ⟨56957, by norm_num, by decide, by decide⟩
private theorem exists_338 :
    ∃ p : ℕ, Nat.Prime p ∧ 338 * (338 + 1) / 2 < p ∧ p ≤ (338 + 1) * (338 + 2) / 2 := by
  refine ⟨57301, by norm_num, by decide, by decide⟩
private theorem exists_339 :
    ∃ p : ℕ, Nat.Prime p ∧ 339 * (339 + 1) / 2 < p ∧ p ≤ (339 + 1) * (339 + 2) / 2 := by
  refine ⟨57637, by norm_num, by decide, by decide⟩
private theorem exists_340 :
    ∃ p : ℕ, Nat.Prime p ∧ 340 * (340 + 1) / 2 < p ∧ p ≤ (340 + 1) * (340 + 2) / 2 := by
  refine ⟨57973, by norm_num, by decide, by decide⟩
private theorem exists_341 :
    ∃ p : ℕ, Nat.Prime p ∧ 341 * (341 + 1) / 2 < p ∧ p ≤ (341 + 1) * (341 + 2) / 2 := by
  refine ⟨58313, by norm_num, by decide, by decide⟩
private theorem exists_342 :
    ∃ p : ℕ, Nat.Prime p ∧ 342 * (342 + 1) / 2 < p ∧ p ≤ (342 + 1) * (342 + 2) / 2 := by
  refine ⟨58657, by norm_num, by decide, by decide⟩
private theorem exists_343 :
    ∃ p : ℕ, Nat.Prime p ∧ 343 * (343 + 1) / 2 < p ∧ p ≤ (343 + 1) * (343 + 2) / 2 := by
  refine ⟨58997, by norm_num, by decide, by decide⟩
private theorem exists_344 :
    ∃ p : ℕ, Nat.Prime p ∧ 344 * (344 + 1) / 2 < p ∧ p ≤ (344 + 1) * (344 + 2) / 2 := by
  refine ⟨59341, by norm_num, by decide, by decide⟩
private theorem exists_345 :
    ∃ p : ℕ, Nat.Prime p ∧ 345 * (345 + 1) / 2 < p ∧ p ≤ (345 + 1) * (345 + 2) / 2 := by
  refine ⟨59693, by norm_num, by decide, by decide⟩
private theorem exists_346 :
    ∃ p : ℕ, Nat.Prime p ∧ 346 * (346 + 1) / 2 < p ∧ p ≤ (346 + 1) * (346 + 2) / 2 := by
  refine ⟨60037, by norm_num, by decide, by decide⟩
private theorem exists_347 :
    ∃ p : ℕ, Nat.Prime p ∧ 347 * (347 + 1) / 2 < p ∧ p ≤ (347 + 1) * (347 + 2) / 2 := by
  refine ⟨60383, by norm_num, by decide, by decide⟩
private theorem exists_348 :
    ∃ p : ℕ, Nat.Prime p ∧ 348 * (348 + 1) / 2 < p ∧ p ≤ (348 + 1) * (348 + 2) / 2 := by
  refine ⟨60727, by norm_num, by decide, by decide⟩
private theorem exists_349 :
    ∃ p : ℕ, Nat.Prime p ∧ 349 * (349 + 1) / 2 < p ∧ p ≤ (349 + 1) * (349 + 2) / 2 := by
  refine ⟨61091, by norm_num, by decide, by decide⟩
private theorem exists_350 :
    ∃ p : ℕ, Nat.Prime p ∧ 350 * (350 + 1) / 2 < p ∧ p ≤ (350 + 1) * (350 + 2) / 2 := by
  refine ⟨61441, by norm_num, by decide, by decide⟩
private theorem exists_351 :
    ∃ p : ℕ, Nat.Prime p ∧ 351 * (351 + 1) / 2 < p ∧ p ≤ (351 + 1) * (351 + 2) / 2 := by
  refine ⟨61781, by norm_num, by decide, by decide⟩
private theorem exists_352 :
    ∃ p : ℕ, Nat.Prime p ∧ 352 * (352 + 1) / 2 < p ∧ p ≤ (352 + 1) * (352 + 2) / 2 := by
  refine ⟨62129, by norm_num, by decide, by decide⟩
private theorem exists_353 :
    ∃ p : ℕ, Nat.Prime p ∧ 353 * (353 + 1) / 2 < p ∧ p ≤ (353 + 1) * (353 + 2) / 2 := by
  refine ⟨62483, by norm_num, by decide, by decide⟩
private theorem exists_354 :
    ∃ p : ℕ, Nat.Prime p ∧ 354 * (354 + 1) / 2 < p ∧ p ≤ (354 + 1) * (354 + 2) / 2 := by
  refine ⟨62851, by norm_num, by decide, by decide⟩
private theorem exists_355 :
    ∃ p : ℕ, Nat.Prime p ∧ 355 * (355 + 1) / 2 < p ∧ p ≤ (355 + 1) * (355 + 2) / 2 := by
  refine ⟨63197, by norm_num, by decide, by decide⟩
private theorem exists_356 :
    ∃ p : ℕ, Nat.Prime p ∧ 356 * (356 + 1) / 2 < p ∧ p ≤ (356 + 1) * (356 + 2) / 2 := by
  refine ⟨63559, by norm_num, by decide, by decide⟩
private theorem exists_357 :
    ∃ p : ℕ, Nat.Prime p ∧ 357 * (357 + 1) / 2 < p ∧ p ≤ (357 + 1) * (357 + 2) / 2 := by
  refine ⟨63907, by norm_num, by decide, by decide⟩
private theorem exists_358 :
    ∃ p : ℕ, Nat.Prime p ∧ 358 * (358 + 1) / 2 < p ∧ p ≤ (358 + 1) * (358 + 2) / 2 := by
  refine ⟨64271, by norm_num, by decide, by decide⟩
private theorem exists_359 :
    ∃ p : ℕ, Nat.Prime p ∧ 359 * (359 + 1) / 2 < p ∧ p ≤ (359 + 1) * (359 + 2) / 2 := by
  refine ⟨64621, by norm_num, by decide, by decide⟩
private theorem exists_360 :
    ∃ p : ℕ, Nat.Prime p ∧ 360 * (360 + 1) / 2 < p ∧ p ≤ (360 + 1) * (360 + 2) / 2 := by
  refine ⟨64997, by norm_num, by decide, by decide⟩
private theorem exists_361 :
    ∃ p : ℕ, Nat.Prime p ∧ 361 * (361 + 1) / 2 < p ∧ p ≤ (361 + 1) * (361 + 2) / 2 := by
  refine ⟨65353, by norm_num, by decide, by decide⟩
private theorem exists_362 :
    ∃ p : ℕ, Nat.Prime p ∧ 362 * (362 + 1) / 2 < p ∧ p ≤ (362 + 1) * (362 + 2) / 2 := by
  refine ⟨65707, by norm_num, by decide, by decide⟩
private theorem exists_363 :
    ∃ p : ℕ, Nat.Prime p ∧ 363 * (363 + 1) / 2 < p ∧ p ≤ (363 + 1) * (363 + 2) / 2 := by
  refine ⟨66067, by norm_num, by decide, by decide⟩
private theorem exists_364 :
    ∃ p : ℕ, Nat.Prime p ∧ 364 * (364 + 1) / 2 < p ∧ p ≤ (364 + 1) * (364 + 2) / 2 := by
  refine ⟨66431, by norm_num, by decide, by decide⟩
private theorem exists_365 :
    ∃ p : ℕ, Nat.Prime p ∧ 365 * (365 + 1) / 2 < p ∧ p ≤ (365 + 1) * (365 + 2) / 2 := by
  refine ⟨66797, by norm_num, by decide, by decide⟩
private theorem exists_366 :
    ∃ p : ℕ, Nat.Prime p ∧ 366 * (366 + 1) / 2 < p ∧ p ≤ (366 + 1) * (366 + 2) / 2 := by
  refine ⟨67169, by norm_num, by decide, by decide⟩
private theorem exists_367 :
    ∃ p : ℕ, Nat.Prime p ∧ 367 * (367 + 1) / 2 < p ∧ p ≤ (367 + 1) * (367 + 2) / 2 := by
  refine ⟨67531, by norm_num, by decide, by decide⟩
private theorem exists_368 :
    ∃ p : ℕ, Nat.Prime p ∧ 368 * (368 + 1) / 2 < p ∧ p ≤ (368 + 1) * (368 + 2) / 2 := by
  refine ⟨67901, by norm_num, by decide, by decide⟩
private theorem exists_369 :
    ∃ p : ℕ, Nat.Prime p ∧ 369 * (369 + 1) / 2 < p ∧ p ≤ (369 + 1) * (369 + 2) / 2 := by
  refine ⟨68279, by norm_num, by decide, by decide⟩
private theorem exists_370 :
    ∃ p : ℕ, Nat.Prime p ∧ 370 * (370 + 1) / 2 < p ∧ p ≤ (370 + 1) * (370 + 2) / 2 := by
  refine ⟨68639, by norm_num, by decide, by decide⟩
private theorem exists_371 :
    ∃ p : ℕ, Nat.Prime p ∧ 371 * (371 + 1) / 2 < p ∧ p ≤ (371 + 1) * (371 + 2) / 2 := by
  refine ⟨69011, by norm_num, by decide, by decide⟩
private theorem exists_372 :
    ∃ p : ℕ, Nat.Prime p ∧ 372 * (372 + 1) / 2 < p ∧ p ≤ (372 + 1) * (372 + 2) / 2 := by
  refine ⟨69379, by norm_num, by decide, by decide⟩
private theorem exists_373 :
    ∃ p : ℕ, Nat.Prime p ∧ 373 * (373 + 1) / 2 < p ∧ p ≤ (373 + 1) * (373 + 2) / 2 := by
  refine ⟨69761, by norm_num, by decide, by decide⟩
private theorem exists_374 :
    ∃ p : ℕ, Nat.Prime p ∧ 374 * (374 + 1) / 2 < p ∧ p ≤ (374 + 1) * (374 + 2) / 2 := by
  refine ⟨70139, by norm_num, by decide, by decide⟩
private theorem exists_375 :
    ∃ p : ℕ, Nat.Prime p ∧ 375 * (375 + 1) / 2 < p ∧ p ≤ (375 + 1) * (375 + 2) / 2 := by
  refine ⟨70501, by norm_num, by decide, by decide⟩
private theorem exists_376 :
    ∃ p : ℕ, Nat.Prime p ∧ 376 * (376 + 1) / 2 < p ∧ p ≤ (376 + 1) * (376 + 2) / 2 := by
  refine ⟨70877, by norm_num, by decide, by decide⟩
private theorem exists_377 :
    ∃ p : ℕ, Nat.Prime p ∧ 377 * (377 + 1) / 2 < p ∧ p ≤ (377 + 1) * (377 + 2) / 2 := by
  refine ⟨71257, by norm_num, by decide, by decide⟩
private theorem exists_378 :
    ∃ p : ℕ, Nat.Prime p ∧ 378 * (378 + 1) / 2 < p ∧ p ≤ (378 + 1) * (378 + 2) / 2 := by
  refine ⟨71633, by norm_num, by decide, by decide⟩
private theorem exists_379 :
    ∃ p : ℕ, Nat.Prime p ∧ 379 * (379 + 1) / 2 < p ∧ p ≤ (379 + 1) * (379 + 2) / 2 := by
  refine ⟨72019, by norm_num, by decide, by decide⟩
private theorem exists_380 :
    ∃ p : ℕ, Nat.Prime p ∧ 380 * (380 + 1) / 2 < p ∧ p ≤ (380 + 1) * (380 + 2) / 2 := by
  refine ⟨72421, by norm_num, by decide, by decide⟩
private theorem exists_381 :
    ∃ p : ℕ, Nat.Prime p ∧ 381 * (381 + 1) / 2 < p ∧ p ≤ (381 + 1) * (381 + 2) / 2 := by
  refine ⟨72797, by norm_num, by decide, by decide⟩
private theorem exists_382 :
    ∃ p : ℕ, Nat.Prime p ∧ 382 * (382 + 1) / 2 < p ∧ p ≤ (382 + 1) * (382 + 2) / 2 := by
  refine ⟨73181, by norm_num, by decide, by decide⟩
private theorem exists_383 :
    ∃ p : ℕ, Nat.Prime p ∧ 383 * (383 + 1) / 2 < p ∧ p ≤ (383 + 1) * (383 + 2) / 2 := by
  refine ⟨73547, by norm_num, by decide, by decide⟩
private theorem exists_384 :
    ∃ p : ℕ, Nat.Prime p ∧ 384 * (384 + 1) / 2 < p ∧ p ≤ (384 + 1) * (384 + 2) / 2 := by
  refine ⟨73939, by norm_num, by decide, by decide⟩
private theorem exists_385 :
    ∃ p : ℕ, Nat.Prime p ∧ 385 * (385 + 1) / 2 < p ∧ p ≤ (385 + 1) * (385 + 2) / 2 := by
  refine ⟨74311, by norm_num, by decide, by decide⟩
private theorem exists_386 :
    ∃ p : ℕ, Nat.Prime p ∧ 386 * (386 + 1) / 2 < p ∧ p ≤ (386 + 1) * (386 + 2) / 2 := by
  refine ⟨74699, by norm_num, by decide, by decide⟩
private theorem exists_387 :
    ∃ p : ℕ, Nat.Prime p ∧ 387 * (387 + 1) / 2 < p ∧ p ≤ (387 + 1) * (387 + 2) / 2 := by
  refine ⟨75079, by norm_num, by decide, by decide⟩
private theorem exists_388 :
    ∃ p : ℕ, Nat.Prime p ∧ 388 * (388 + 1) / 2 < p ∧ p ≤ (388 + 1) * (388 + 2) / 2 := by
  refine ⟨75479, by norm_num, by decide, by decide⟩
private theorem exists_389 :
    ∃ p : ℕ, Nat.Prime p ∧ 389 * (389 + 1) / 2 < p ∧ p ≤ (389 + 1) * (389 + 2) / 2 := by
  refine ⟨75869, by norm_num, by decide, by decide⟩
private theorem exists_390 :
    ∃ p : ℕ, Nat.Prime p ∧ 390 * (390 + 1) / 2 < p ∧ p ≤ (390 + 1) * (390 + 2) / 2 := by
  refine ⟨76249, by norm_num, by decide, by decide⟩
private theorem exists_391 :
    ∃ p : ℕ, Nat.Prime p ∧ 391 * (391 + 1) / 2 < p ∧ p ≤ (391 + 1) * (391 + 2) / 2 := by
  refine ⟨76649, by norm_num, by decide, by decide⟩
private theorem exists_392 :
    ∃ p : ℕ, Nat.Prime p ∧ 392 * (392 + 1) / 2 < p ∧ p ≤ (392 + 1) * (392 + 2) / 2 := by
  refine ⟨77029, by norm_num, by decide, by decide⟩
private theorem exists_393 :
    ∃ p : ℕ, Nat.Prime p ∧ 393 * (393 + 1) / 2 < p ∧ p ≤ (393 + 1) * (393 + 2) / 2 := by
  refine ⟨77431, by norm_num, by decide, by decide⟩
private theorem exists_394 :
    ∃ p : ℕ, Nat.Prime p ∧ 394 * (394 + 1) / 2 < p ∧ p ≤ (394 + 1) * (394 + 2) / 2 := by
  refine ⟨77839, by norm_num, by decide, by decide⟩
private theorem exists_395 :
    ∃ p : ℕ, Nat.Prime p ∧ 395 * (395 + 1) / 2 < p ∧ p ≤ (395 + 1) * (395 + 2) / 2 := by
  refine ⟨78229, by norm_num, by decide, by decide⟩
private theorem exists_396 :
    ∃ p : ℕ, Nat.Prime p ∧ 396 * (396 + 1) / 2 < p ∧ p ≤ (396 + 1) * (396 + 2) / 2 := by
  refine ⟨78607, by norm_num, by decide, by decide⟩
private theorem exists_397 :
    ∃ p : ℕ, Nat.Prime p ∧ 397 * (397 + 1) / 2 < p ∧ p ≤ (397 + 1) * (397 + 2) / 2 := by
  refine ⟨79031, by norm_num, by decide, by decide⟩
private theorem exists_398 :
    ∃ p : ℕ, Nat.Prime p ∧ 398 * (398 + 1) / 2 < p ∧ p ≤ (398 + 1) * (398 + 2) / 2 := by
  refine ⟨79411, by norm_num, by decide, by decide⟩
private theorem exists_399 :
    ∃ p : ℕ, Nat.Prime p ∧ 399 * (399 + 1) / 2 < p ∧ p ≤ (399 + 1) * (399 + 2) / 2 := by
  refine ⟨79801, by norm_num, by decide, by decide⟩
private theorem exists_400 :
    ∃ p : ℕ, Nat.Prime p ∧ 400 * (400 + 1) / 2 < p ∧ p ≤ (400 + 1) * (400 + 2) / 2 := by
  refine ⟨80207, by norm_num, by decide, by decide⟩

private theorem exists_block_251_270 (n : ℕ) (hlo : 251 ≤ n) (hhi : n ≤ 270) :
    ∃ p : ℕ, Nat.Prime p ∧ n * (n + 1) / 2 < p ∧ p ≤ (n + 1) * (n + 2) / 2 := by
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
    ∃ p : ℕ, Nat.Prime p ∧ n * (n + 1) / 2 < p ∧ p ≤ (n + 1) * (n + 2) / 2 := by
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
    ∃ p : ℕ, Nat.Prime p ∧ n * (n + 1) / 2 < p ∧ p ≤ (n + 1) * (n + 2) / 2 := by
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
    ∃ p : ℕ, Nat.Prime p ∧ n * (n + 1) / 2 < p ∧ p ≤ (n + 1) * (n + 2) / 2 := by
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
    ∃ p : ℕ, Nat.Prime p ∧ n * (n + 1) / 2 < p ∧ p ≤ (n + 1) * (n + 2) / 2 := by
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
    ∃ p : ℕ, Nat.Prime p ∧ n * (n + 1) / 2 < p ∧ p ≤ (n + 1) * (n + 2) / 2 := by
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
    ∃ p : ℕ, Nat.Prime p ∧ n * (n + 1) / 2 < p ∧ p ≤ (n + 1) * (n + 2) / 2 := by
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
    ∃ p : ℕ, Nat.Prime p ∧ n * (n + 1) / 2 < p ∧ p ≤ (n + 1) * (n + 2) / 2 := by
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
    ∃ p : ℕ, Nat.Prime p ∧ n * (n + 1) / 2 < p ∧ p ≤ (n + 1) * (n + 2) / 2 := by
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
  ∀ n : ℕ, 250 < n → n ≤ 400 →
    ∃ p : ℕ, Nat.Prime p ∧ n * (n + 1) / 2 < p ∧ p ≤ (n + 1) * (n + 2) / 2

def H2 : Prop :=
  ∀ n : ℕ, 400 < n →
    ∃ p : ℕ, Nat.Prime p ∧ n * (n + 1) / 2 < p ∧ p ≤ (n + 1) * (n + 2) / 2

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a065382_R1.H2 := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 400 n with h | h
  · exact h2 n h
  · exact h1 n hn h

end OMA.R_oeis_a065382_R1_H2_R1
