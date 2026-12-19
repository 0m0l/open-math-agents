import OMAReductions.R_oeis_a249112_R1
import Mathlib

/-
  Every n with 200 < n ≤ 350 has two distinct positive triangular offsets that
  make n plus the offset prime. The leftover is the same claim for every n > 350.
-/

namespace OMA.R_oeis_a249112_R1_H2_R1

private theorem prime_211 : Nat.Prime 211 := by norm_num
private theorem prime_223 : Nat.Prime 223 := by norm_num
private theorem prime_227 : Nat.Prime 227 := by norm_num
private theorem prime_229 : Nat.Prime 229 := by norm_num
private theorem prime_233 : Nat.Prime 233 := by norm_num
private theorem prime_239 : Nat.Prime 239 := by norm_num
private theorem prime_241 : Nat.Prime 241 := by norm_num
private theorem prime_251 : Nat.Prime 251 := by norm_num
private theorem prime_257 : Nat.Prime 257 := by norm_num
private theorem prime_263 : Nat.Prime 263 := by norm_num
private theorem prime_269 : Nat.Prime 269 := by norm_num
private theorem prime_271 : Nat.Prime 271 := by norm_num
private theorem prime_277 : Nat.Prime 277 := by norm_num
private theorem prime_281 : Nat.Prime 281 := by norm_num
private theorem prime_283 : Nat.Prime 283 := by norm_num
private theorem prime_293 : Nat.Prime 293 := by norm_num
private theorem prime_307 : Nat.Prime 307 := by norm_num
private theorem prime_311 : Nat.Prime 311 := by norm_num
private theorem prime_313 : Nat.Prime 313 := by norm_num
private theorem prime_317 : Nat.Prime 317 := by norm_num
private theorem prime_331 : Nat.Prime 331 := by norm_num
private theorem prime_337 : Nat.Prime 337 := by norm_num
private theorem prime_347 : Nat.Prime 347 := by norm_num
private theorem prime_349 : Nat.Prime 349 := by norm_num
private theorem prime_353 : Nat.Prime 353 := by norm_num
private theorem prime_359 : Nat.Prime 359 := by norm_num
private theorem prime_367 : Nat.Prime 367 := by norm_num
private theorem prime_373 : Nat.Prime 373 := by norm_num
private theorem prime_379 : Nat.Prime 379 := by norm_num
private theorem prime_383 : Nat.Prime 383 := by norm_num
private theorem prime_389 : Nat.Prime 389 := by norm_num
private theorem prime_397 : Nat.Prime 397 := by norm_num
private theorem prime_401 : Nat.Prime 401 := by norm_num
private theorem prime_409 : Nat.Prime 409 := by norm_num
private theorem prime_419 : Nat.Prime 419 := by norm_num
private theorem prime_421 : Nat.Prime 421 := by norm_num
private theorem prime_431 : Nat.Prime 431 := by norm_num
private theorem prime_433 : Nat.Prime 433 := by norm_num
private theorem prime_439 : Nat.Prime 439 := by norm_num
private theorem prime_449 : Nat.Prime 449 := by norm_num
private theorem prime_457 : Nat.Prime 457 := by norm_num
private theorem prime_463 : Nat.Prime 463 := by norm_num
private theorem prime_487 : Nat.Prime 487 := by norm_num
private theorem prime_491 : Nat.Prime 491 := by norm_num
private theorem prime_499 : Nat.Prime 499 := by norm_num
private theorem prime_503 : Nat.Prime 503 := by norm_num
private theorem prime_509 : Nat.Prime 509 := by norm_num
private theorem prime_523 : Nat.Prime 523 := by norm_num
private theorem prime_541 : Nat.Prime 541 := by norm_num
private theorem prime_547 : Nat.Prime 547 := by norm_num
private theorem prime_571 : Nat.Prime 571 := by norm_num
private theorem prime_577 : Nat.Prime 577 := by norm_num
private theorem prime_613 : Nat.Prime 613 := by norm_num
private theorem prime_631 : Nat.Prime 631 := by norm_num
private theorem prime_643 : Nat.Prime 643 := by norm_num
private theorem prime_661 : Nat.Prime 661 := by norm_num
private theorem prime_719 : Nat.Prime 719 := by norm_num
private theorem prime_727 : Nat.Prime 727 := by norm_num
private theorem prime_739 : Nat.Prime 739 := by norm_num
private theorem prime_751 : Nat.Prime 751 := by norm_num
private theorem prime_787 : Nat.Prime 787 := by norm_num
private theorem prime_811 : Nat.Prime 811 := by norm_num
private theorem prime_829 : Nat.Prime 829 := by norm_num
private theorem prime_857 : Nat.Prime 857 := by norm_num
private theorem prime_859 : Nat.Prime 859 := by norm_num
private theorem prime_863 : Nat.Prime 863 := by norm_num
private theorem prime_881 : Nat.Prime 881 := by norm_num
private theorem prime_907 : Nat.Prime 907 := by norm_num
private theorem prime_967 : Nat.Prime 967 := by norm_num
private theorem prime_1171 : Nat.Prime 1171 := by norm_num
private theorem prime_1237 : Nat.Prime 1237 := by norm_num
private theorem prime_1381 : Nat.Prime 1381 := by norm_num
private theorem prime_1657 : Nat.Prime 1657 := by norm_num
private theorem prime_1693 : Nat.Prime 1693 := by norm_num
private theorem prime_2011 : Nat.Prime 2011 := by norm_num

private theorem exists_201 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (201 + k₁ * (k₁ + 1) / 2).Prime ∧ (201 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨4, 7, by decide, by decide, prime_211, prime_229⟩
private theorem exists_202 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (202 + k₁ * (k₁ + 1) / 2).Prime ∧ (202 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨6, 10, by decide, by decide, prime_223, prime_257⟩
private theorem exists_203 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (203 + k₁ * (k₁ + 1) / 2).Prime ∧ (203 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨8, 11, by decide, by decide, prime_239, prime_269⟩
private theorem exists_204 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (204 + k₁ * (k₁ + 1) / 2).Prime ∧ (204 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨22, 37, by decide, by decide, prime_457, prime_907⟩
private theorem exists_205 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (205 + k₁ * (k₁ + 1) / 2).Prime ∧ (205 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨3, 7, by decide, by decide, prime_211, prime_233⟩
private theorem exists_206 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (206 + k₁ * (k₁ + 1) / 2).Prime ∧ (206 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨6, 9, by decide, by decide, prime_227, prime_251⟩
private theorem exists_207 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (207 + k₁ * (k₁ + 1) / 2).Prime ∧ (207 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨19, 28, by decide, by decide, prime_397, prime_613⟩
private theorem exists_208 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (208 + k₁ * (k₁ + 1) / 2).Prime ∧ (208 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨2, 5, by decide, by decide, prime_211, prime_223⟩
private theorem exists_209 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (209 + k₁ * (k₁ + 1) / 2).Prime ∧ (209 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨20, 24, by decide, by decide, prime_419, prime_509⟩
private theorem exists_210 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (210 + k₁ * (k₁ + 1) / 2).Prime ∧ (210 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨1, 22, by decide, by decide, prime_211, prime_463⟩
private theorem exists_211 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (211 + k₁ * (k₁ + 1) / 2).Prime ∧ (211 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨7, 11, by decide, by decide, prime_239, prime_277⟩
private theorem exists_212 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (212 + k₁ * (k₁ + 1) / 2).Prime ∧ (212 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨5, 6, by decide, by decide, prime_227, prime_233⟩
private theorem exists_213 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (213 + k₁ * (k₁ + 1) / 2).Prime ∧ (213 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨4, 7, by decide, by decide, prime_223, prime_241⟩
private theorem exists_214 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (214 + k₁ * (k₁ + 1) / 2).Prime ∧ (214 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨5, 10, by decide, by decide, prime_229, prime_269⟩
private theorem exists_215 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (215 + k₁ * (k₁ + 1) / 2).Prime ∧ (215 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨8, 11, by decide, by decide, prime_251, prime_281⟩
private theorem exists_216 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (216 + k₁ * (k₁ + 1) / 2).Prime ∧ (216 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨10, 13, by decide, by decide, prime_271, prime_307⟩
private theorem exists_217 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (217 + k₁ * (k₁ + 1) / 2).Prime ∧ (217 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨3, 4, by decide, by decide, prime_223, prime_227⟩
private theorem exists_218 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (218 + k₁ * (k₁ + 1) / 2).Prime ∧ (218 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨5, 6, by decide, by decide, prime_233, prime_239⟩
private theorem exists_219 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (219 + k₁ * (k₁ + 1) / 2).Prime ∧ (219 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨4, 19, by decide, by decide, prime_229, prime_409⟩
private theorem exists_220 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (220 + k₁ * (k₁ + 1) / 2).Prime ∧ (220 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨2, 6, by decide, by decide, prime_223, prime_241⟩
private theorem exists_221 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (221 + k₁ * (k₁ + 1) / 2).Prime ∧ (221 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨3, 8, by decide, by decide, prime_227, prime_257⟩
private theorem exists_222 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (222 + k₁ * (k₁ + 1) / 2).Prime ∧ (222 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨1, 10, by decide, by decide, prime_223, prime_277⟩
private theorem exists_223 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (223 + k₁ * (k₁ + 1) / 2).Prime ∧ (223 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨3, 4, by decide, by decide, prime_229, prime_233⟩
private theorem exists_224 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (224 + k₁ * (k₁ + 1) / 2).Prime ∧ (224 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨2, 5, by decide, by decide, prime_227, prime_239⟩
private theorem exists_225 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (225 + k₁ * (k₁ + 1) / 2).Prime ∧ (225 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨28, 43, by decide, by decide, prime_631, prime_1171⟩
private theorem exists_226 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (226 + k₁ * (k₁ + 1) / 2).Prime ∧ (226 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨1, 2, by decide, by decide, prime_227, prime_229⟩
private theorem exists_227 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (227 + k₁ * (k₁ + 1) / 2).Prime ∧ (227 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨3, 8, by decide, by decide, prime_233, prime_263⟩
private theorem exists_228 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (228 + k₁ * (k₁ + 1) / 2).Prime ∧ (228 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨1, 10, by decide, by decide, prime_229, prime_283⟩
private theorem exists_229 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (229 + k₁ * (k₁ + 1) / 2).Prime ∧ (229 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨4, 7, by decide, by decide, prime_239, prime_257⟩
private theorem exists_230 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (230 + k₁ * (k₁ + 1) / 2).Prime ∧ (230 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨2, 6, by decide, by decide, prime_233, prime_251⟩
private theorem exists_231 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (231 + k₁ * (k₁ + 1) / 2).Prime ∧ (231 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨4, 16, by decide, by decide, prime_241, prime_367⟩
private theorem exists_232 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (232 + k₁ * (k₁ + 1) / 2).Prime ∧ (232 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨1, 9, by decide, by decide, prime_233, prime_277⟩
private theorem exists_233 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (233 + k₁ * (k₁ + 1) / 2).Prime ∧ (233 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨3, 8, by decide, by decide, prime_239, prime_269⟩
private theorem exists_234 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (234 + k₁ * (k₁ + 1) / 2).Prime ∧ (234 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨22, 34, by decide, by decide, prime_487, prime_829⟩
private theorem exists_235 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (235 + k₁ * (k₁ + 1) / 2).Prime ∧ (235 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨3, 7, by decide, by decide, prime_241, prime_263⟩
private theorem exists_236 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (236 + k₁ * (k₁ + 1) / 2).Prime ∧ (236 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨2, 5, by decide, by decide, prime_239, prime_251⟩
private theorem exists_237 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (237 + k₁ * (k₁ + 1) / 2).Prime ∧ (237 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨16, 28, by decide, by decide, prime_373, prime_643⟩
private theorem exists_238 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (238 + k₁ * (k₁ + 1) / 2).Prime ∧ (238 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨1, 2, by decide, by decide, prime_239, prime_241⟩
private theorem exists_239 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (239 + k₁ * (k₁ + 1) / 2).Prime ∧ (239 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨12, 15, by decide, by decide, prime_317, prime_359⟩
private theorem exists_240 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (240 + k₁ * (k₁ + 1) / 2).Prime ∧ (240 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨1, 13, by decide, by decide, prime_241, prime_331⟩
private theorem exists_241 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (241 + k₁ * (k₁ + 1) / 2).Prime ∧ (241 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨4, 7, by decide, by decide, prime_251, prime_269⟩
private theorem exists_242 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (242 + k₁ * (k₁ + 1) / 2).Prime ∧ (242 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨5, 6, by decide, by decide, prime_257, prime_263⟩
private theorem exists_243 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (243 + k₁ * (k₁ + 1) / 2).Prime ∧ (243 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨7, 16, by decide, by decide, prime_271, prime_379⟩
private theorem exists_244 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (244 + k₁ * (k₁ + 1) / 2).Prime ∧ (244 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨14, 17, by decide, by decide, prime_349, prime_397⟩
private theorem exists_245 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (245 + k₁ * (k₁ + 1) / 2).Prime ∧ (245 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨3, 8, by decide, by decide, prime_251, prime_281⟩
private theorem exists_246 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (246 + k₁ * (k₁ + 1) / 2).Prime ∧ (246 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨13, 22, by decide, by decide, prime_337, prime_499⟩
private theorem exists_247 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (247 + k₁ * (k₁ + 1) / 2).Prime ∧ (247 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨4, 8, by decide, by decide, prime_257, prime_283⟩
private theorem exists_248 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (248 + k₁ * (k₁ + 1) / 2).Prime ∧ (248 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨2, 5, by decide, by decide, prime_251, prime_263⟩
private theorem exists_249 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (249 + k₁ * (k₁ + 1) / 2).Prime ∧ (249 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨7, 19, by decide, by decide, prime_277, prime_439⟩
private theorem exists_250 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (250 + k₁ * (k₁ + 1) / 2).Prime ∧ (250 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨1, 6, by decide, by decide, prime_251, prime_271⟩
private theorem exists_251 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (251 + k₁ * (k₁ + 1) / 2).Prime ∧ (251 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨3, 11, by decide, by decide, prime_257, prime_317⟩
private theorem exists_252 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (252 + k₁ * (k₁ + 1) / 2).Prime ∧ (252 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨10, 25, by decide, by decide, prime_307, prime_577⟩
private theorem exists_253 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (253 + k₁ * (k₁ + 1) / 2).Prime ∧ (253 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨4, 7, by decide, by decide, prime_263, prime_281⟩
private theorem exists_254 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (254 + k₁ * (k₁ + 1) / 2).Prime ∧ (254 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨2, 5, by decide, by decide, prime_257, prime_269⟩
private theorem exists_255 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (255 + k₁ * (k₁ + 1) / 2).Prime ∧ (255 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨7, 28, by decide, by decide, prime_283, prime_661⟩
private theorem exists_256 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (256 + k₁ * (k₁ + 1) / 2).Prime ∧ (256 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨1, 5, by decide, by decide, prime_257, prime_271⟩
private theorem exists_257 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (257 + k₁ * (k₁ + 1) / 2).Prime ∧ (257 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨3, 8, by decide, by decide, prime_263, prime_293⟩
private theorem exists_258 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (258 + k₁ * (k₁ + 1) / 2).Prime ∧ (258 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨10, 13, by decide, by decide, prime_313, prime_349⟩
private theorem exists_259 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (259 + k₁ * (k₁ + 1) / 2).Prime ∧ (259 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨4, 12, by decide, by decide, prime_269, prime_337⟩
private theorem exists_260 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (260 + k₁ * (k₁ + 1) / 2).Prime ∧ (260 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨2, 6, by decide, by decide, prime_263, prime_281⟩
private theorem exists_261 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (261 + k₁ * (k₁ + 1) / 2).Prime ∧ (261 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨4, 16, by decide, by decide, prime_271, prime_397⟩
private theorem exists_262 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (262 + k₁ * (k₁ + 1) / 2).Prime ∧ (262 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨1, 5, by decide, by decide, prime_263, prime_277⟩
private theorem exists_263 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (263 + k₁ * (k₁ + 1) / 2).Prime ∧ (263 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨3, 15, by decide, by decide, prime_269, prime_383⟩
private theorem exists_264 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (264 + k₁ * (k₁ + 1) / 2).Prime ∧ (264 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨34, 37, by decide, by decide, prime_859, prime_967⟩
private theorem exists_265 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (265 + k₁ * (k₁ + 1) / 2).Prime ∧ (265 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨3, 7, by decide, by decide, prime_271, prime_293⟩
private theorem exists_266 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (266 + k₁ * (k₁ + 1) / 2).Prime ∧ (266 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨2, 5, by decide, by decide, prime_269, prime_281⟩
private theorem exists_267 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (267 + k₁ * (k₁ + 1) / 2).Prime ∧ (267 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨4, 19, by decide, by decide, prime_277, prime_457⟩
private theorem exists_268 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (268 + k₁ * (k₁ + 1) / 2).Prime ∧ (268 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨1, 2, by decide, by decide, prime_269, prime_271⟩
private theorem exists_269 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (269 + k₁ * (k₁ + 1) / 2).Prime ∧ (269 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨12, 15, by decide, by decide, prime_347, prime_389⟩
private theorem exists_270 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (270 + k₁ * (k₁ + 1) / 2).Prime ∧ (270 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨1, 22, by decide, by decide, prime_271, prime_523⟩
private theorem exists_271 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (271 + k₁ * (k₁ + 1) / 2).Prime ∧ (271 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨3, 4, by decide, by decide, prime_277, prime_281⟩
private theorem exists_272 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (272 + k₁ * (k₁ + 1) / 2).Prime ∧ (272 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨6, 9, by decide, by decide, prime_293, prime_317⟩
private theorem exists_273 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (273 + k₁ * (k₁ + 1) / 2).Prime ∧ (273 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨4, 16, by decide, by decide, prime_283, prime_409⟩
private theorem exists_274 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (274 + k₁ * (k₁ + 1) / 2).Prime ∧ (274 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨2, 14, by decide, by decide, prime_277, prime_379⟩
private theorem exists_275 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (275 + k₁ * (k₁ + 1) / 2).Prime ∧ (275 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨3, 8, by decide, by decide, prime_281, prime_311⟩
private theorem exists_276 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (276 + k₁ * (k₁ + 1) / 2).Prime ∧ (276 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨1, 10, by decide, by decide, prime_277, prime_331⟩
private theorem exists_277 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (277 + k₁ * (k₁ + 1) / 2).Prime ∧ (277 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨3, 8, by decide, by decide, prime_283, prime_313⟩
private theorem exists_278 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (278 + k₁ * (k₁ + 1) / 2).Prime ∧ (278 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨2, 5, by decide, by decide, prime_281, prime_293⟩
private theorem exists_279 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (279 + k₁ * (k₁ + 1) / 2).Prime ∧ (279 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨7, 52, by decide, by decide, prime_307, prime_1657⟩
private theorem exists_280 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (280 + k₁ * (k₁ + 1) / 2).Prime ∧ (280 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨1, 2, by decide, by decide, prime_281, prime_283⟩
private theorem exists_281 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (281 + k₁ * (k₁ + 1) / 2).Prime ∧ (281 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨8, 11, by decide, by decide, prime_317, prime_347⟩
private theorem exists_282 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (282 + k₁ * (k₁ + 1) / 2).Prime ∧ (282 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨1, 10, by decide, by decide, prime_283, prime_337⟩
private theorem exists_283 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (283 + k₁ * (k₁ + 1) / 2).Prime ∧ (283 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨4, 7, by decide, by decide, prime_293, prime_311⟩
private theorem exists_284 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (284 + k₁ * (k₁ + 1) / 2).Prime ∧ (284 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨14, 29, by decide, by decide, prime_389, prime_719⟩
private theorem exists_285 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (285 + k₁ * (k₁ + 1) / 2).Prime ∧ (285 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨7, 16, by decide, by decide, prime_313, prime_421⟩
private theorem exists_286 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (286 + k₁ * (k₁ + 1) / 2).Prime ∧ (286 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨6, 9, by decide, by decide, prime_307, prime_331⟩
private theorem exists_287 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (287 + k₁ * (k₁ + 1) / 2).Prime ∧ (287 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨3, 11, by decide, by decide, prime_293, prime_353⟩
private theorem exists_288 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (288 + k₁ * (k₁ + 1) / 2).Prime ∧ (288 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨13, 22, by decide, by decide, prime_379, prime_541⟩
private theorem exists_289 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (289 + k₁ * (k₁ + 1) / 2).Prime ∧ (289 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨7, 12, by decide, by decide, prime_317, prime_367⟩
private theorem exists_290 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (290 + k₁ * (k₁ + 1) / 2).Prime ∧ (290 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨2, 6, by decide, by decide, prime_293, prime_311⟩
private theorem exists_291 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (291 + k₁ * (k₁ + 1) / 2).Prime ∧ (291 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨31, 43, by decide, by decide, prime_787, prime_1237⟩
private theorem exists_292 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (292 + k₁ * (k₁ + 1) / 2).Prime ∧ (292 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨1, 5, by decide, by decide, prime_293, prime_307⟩
private theorem exists_293 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (293 + k₁ * (k₁ + 1) / 2).Prime ∧ (293 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨11, 20, by decide, by decide, prime_359, prime_503⟩
private theorem exists_294 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (294 + k₁ * (k₁ + 1) / 2).Prime ∧ (294 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨10, 22, by decide, by decide, prime_349, prime_547⟩
private theorem exists_295 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (295 + k₁ * (k₁ + 1) / 2).Prime ∧ (295 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨8, 12, by decide, by decide, prime_331, prime_373⟩
private theorem exists_296 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (296 + k₁ * (k₁ + 1) / 2).Prime ∧ (296 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨5, 6, by decide, by decide, prime_311, prime_317⟩
private theorem exists_297 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (297 + k₁ * (k₁ + 1) / 2).Prime ∧ (297 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨4, 16, by decide, by decide, prime_307, prime_433⟩
private theorem exists_298 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (298 + k₁ * (k₁ + 1) / 2).Prime ∧ (298 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨5, 10, by decide, by decide, prime_313, prime_353⟩
private theorem exists_299 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (299 + k₁ * (k₁ + 1) / 2).Prime ∧ (299 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨15, 20, by decide, by decide, prime_419, prime_509⟩
private theorem exists_300 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (300 + k₁ * (k₁ + 1) / 2).Prime ∧ (300 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨46, 58, by decide, by decide, prime_1381, prime_2011⟩
private theorem exists_301 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (301 + k₁ * (k₁ + 1) / 2).Prime ∧ (301 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨3, 4, by decide, by decide, prime_307, prime_311⟩
private theorem exists_302 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (302 + k₁ * (k₁ + 1) / 2).Prime ∧ (302 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨5, 9, by decide, by decide, prime_317, prime_347⟩
private theorem exists_303 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (303 + k₁ * (k₁ + 1) / 2).Prime ∧ (303 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨4, 7, by decide, by decide, prime_313, prime_331⟩
private theorem exists_304 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (304 + k₁ * (k₁ + 1) / 2).Prime ∧ (304 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨2, 9, by decide, by decide, prime_307, prime_349⟩
private theorem exists_305 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (305 + k₁ * (k₁ + 1) / 2).Prime ∧ (305 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨3, 12, by decide, by decide, prime_311, prime_383⟩
private theorem exists_306 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (306 + k₁ * (k₁ + 1) / 2).Prime ∧ (306 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨1, 13, by decide, by decide, prime_307, prime_397⟩
private theorem exists_307 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (307 + k₁ * (k₁ + 1) / 2).Prime ∧ (307 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨3, 4, by decide, by decide, prime_313, prime_317⟩
private theorem exists_308 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (308 + k₁ * (k₁ + 1) / 2).Prime ∧ (308 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨2, 9, by decide, by decide, prime_311, prime_353⟩
private theorem exists_309 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (309 + k₁ * (k₁ + 1) / 2).Prime ∧ (309 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨7, 19, by decide, by decide, prime_337, prime_499⟩
private theorem exists_310 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (310 + k₁ * (k₁ + 1) / 2).Prime ∧ (310 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨1, 2, by decide, by decide, prime_311, prime_313⟩
private theorem exists_311 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (311 + k₁ * (k₁ + 1) / 2).Prime ∧ (311 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨3, 8, by decide, by decide, prime_317, prime_347⟩
private theorem exists_312 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (312 + k₁ * (k₁ + 1) / 2).Prime ∧ (312 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨1, 10, by decide, by decide, prime_313, prime_367⟩
private theorem exists_313 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (313 + k₁ * (k₁ + 1) / 2).Prime ∧ (313 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨8, 11, by decide, by decide, prime_349, prime_379⟩
private theorem exists_314 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (314 + k₁ * (k₁ + 1) / 2).Prime ∧ (314 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨2, 9, by decide, by decide, prime_317, prime_359⟩
private theorem exists_315 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (315 + k₁ * (k₁ + 1) / 2).Prime ∧ (315 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨31, 52, by decide, by decide, prime_811, prime_1693⟩
private theorem exists_316 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (316 + k₁ * (k₁ + 1) / 2).Prime ∧ (316 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨1, 5, by decide, by decide, prime_317, prime_331⟩
private theorem exists_317 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (317 + k₁ * (k₁ + 1) / 2).Prime ∧ (317 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨8, 11, by decide, by decide, prime_353, prime_383⟩
private theorem exists_318 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (318 + k₁ * (k₁ + 1) / 2).Prime ∧ (318 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨10, 13, by decide, by decide, prime_373, prime_409⟩
private theorem exists_319 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (319 + k₁ * (k₁ + 1) / 2).Prime ∧ (319 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨7, 12, by decide, by decide, prime_347, prime_397⟩
private theorem exists_320 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (320 + k₁ * (k₁ + 1) / 2).Prime ∧ (320 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨18, 33, by decide, by decide, prime_491, prime_881⟩
private theorem exists_321 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (321 + k₁ * (k₁ + 1) / 2).Prime ∧ (321 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨4, 7, by decide, by decide, prime_331, prime_349⟩
private theorem exists_322 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (322 + k₁ * (k₁ + 1) / 2).Prime ∧ (322 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨5, 9, by decide, by decide, prime_337, prime_367⟩
private theorem exists_323 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (323 + k₁ * (k₁ + 1) / 2).Prime ∧ (323 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨8, 11, by decide, by decide, prime_359, prime_389⟩
private theorem exists_324 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (324 + k₁ * (k₁ + 1) / 2).Prime ∧ (324 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨10, 22, by decide, by decide, prime_379, prime_577⟩
private theorem exists_325 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (325 + k₁ * (k₁ + 1) / 2).Prime ∧ (325 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨3, 7, by decide, by decide, prime_331, prime_353⟩
private theorem exists_326 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (326 + k₁ * (k₁ + 1) / 2).Prime ∧ (326 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨6, 14, by decide, by decide, prime_347, prime_431⟩
private theorem exists_327 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (327 + k₁ * (k₁ + 1) / 2).Prime ∧ (327 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨4, 16, by decide, by decide, prime_337, prime_463⟩
private theorem exists_328 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (328 + k₁ * (k₁ + 1) / 2).Prime ∧ (328 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨2, 6, by decide, by decide, prime_331, prime_349⟩
private theorem exists_329 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (329 + k₁ * (k₁ + 1) / 2).Prime ∧ (329 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨15, 32, by decide, by decide, prime_449, prime_857⟩
private theorem exists_330 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (330 + k₁ * (k₁ + 1) / 2).Prime ∧ (330 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨1, 13, by decide, by decide, prime_331, prime_421⟩
private theorem exists_331 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (331 + k₁ * (k₁ + 1) / 2).Prime ∧ (331 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨3, 7, by decide, by decide, prime_337, prime_359⟩
private theorem exists_332 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (332 + k₁ * (k₁ + 1) / 2).Prime ∧ (332 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨5, 6, by decide, by decide, prime_347, prime_353⟩
private theorem exists_333 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (333 + k₁ * (k₁ + 1) / 2).Prime ∧ (333 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨19, 28, by decide, by decide, prime_523, prime_739⟩
private theorem exists_334 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (334 + k₁ * (k₁ + 1) / 2).Prime ∧ (334 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨2, 5, by decide, by decide, prime_337, prime_349⟩
private theorem exists_335 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (335 + k₁ * (k₁ + 1) / 2).Prime ∧ (335 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨11, 32, by decide, by decide, prime_401, prime_863⟩
private theorem exists_336 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (336 + k₁ * (k₁ + 1) / 2).Prime ∧ (336 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨1, 25, by decide, by decide, prime_337, prime_661⟩
private theorem exists_337 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (337 + k₁ * (k₁ + 1) / 2).Prime ∧ (337 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨4, 8, by decide, by decide, prime_347, prime_373⟩
private theorem exists_338 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (338 + k₁ * (k₁ + 1) / 2).Prime ∧ (338 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨5, 6, by decide, by decide, prime_353, prime_359⟩
private theorem exists_339 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (339 + k₁ * (k₁ + 1) / 2).Prime ∧ (339 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨4, 7, by decide, by decide, prime_349, prime_367⟩
private theorem exists_340 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (340 + k₁ * (k₁ + 1) / 2).Prime ∧ (340 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨13, 21, by decide, by decide, prime_431, prime_571⟩
private theorem exists_341 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (341 + k₁ * (k₁ + 1) / 2).Prime ∧ (341 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨3, 12, by decide, by decide, prime_347, prime_419⟩
private theorem exists_342 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (342 + k₁ * (k₁ + 1) / 2).Prime ∧ (342 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨10, 13, by decide, by decide, prime_397, prime_433⟩
private theorem exists_343 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (343 + k₁ * (k₁ + 1) / 2).Prime ∧ (343 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨3, 4, by decide, by decide, prime_349, prime_353⟩
private theorem exists_344 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (344 + k₁ * (k₁ + 1) / 2).Prime ∧ (344 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨2, 5, by decide, by decide, prime_347, prime_359⟩
private theorem exists_345 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (345 + k₁ * (k₁ + 1) / 2).Prime ∧ (345 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨7, 28, by decide, by decide, prime_373, prime_751⟩
private theorem exists_346 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (346 + k₁ * (k₁ + 1) / 2).Prime ∧ (346 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨1, 2, by decide, by decide, prime_347, prime_349⟩
private theorem exists_347 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (347 + k₁ * (k₁ + 1) / 2).Prime ∧ (347 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨3, 8, by decide, by decide, prime_353, prime_383⟩
private theorem exists_348 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (348 + k₁ * (k₁ + 1) / 2).Prime ∧ (348 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨1, 13, by decide, by decide, prime_349, prime_439⟩
private theorem exists_349 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (349 + k₁ * (k₁ + 1) / 2).Prime ∧ (349 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨4, 27, by decide, by decide, prime_359, prime_727⟩
private theorem exists_350 :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (350 + k₁ * (k₁ + 1) / 2).Prime ∧ (350 + k₂ * (k₂ + 1) / 2).Prime := by
  refine ⟨2, 17, by decide, by decide, prime_353, prime_503⟩

private theorem exists_block_201_220 (n : ℕ) (hlo : 201 ≤ n) (hhi : n ≤ 220) (h1 : 1 ≤ n) :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime := by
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
private theorem exists_block_221_240 (n : ℕ) (hlo : 221 ≤ n) (hhi : n ≤ 240) (h1 : 1 ≤ n) :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime := by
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
private theorem exists_block_241_260 (n : ℕ) (hlo : 241 ≤ n) (hhi : n ≤ 260) (h1 : 1 ≤ n) :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime := by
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
private theorem exists_block_261_280 (n : ℕ) (hlo : 261 ≤ n) (hhi : n ≤ 280) (h1 : 1 ≤ n) :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime := by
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
private theorem exists_block_281_300 (n : ℕ) (hlo : 281 ≤ n) (hhi : n ≤ 300) (h1 : 1 ≤ n) :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime := by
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
private theorem exists_block_301_320 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 320) (h1 : 1 ≤ n) :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime := by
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
private theorem exists_block_321_340 (n : ℕ) (hlo : 321 ≤ n) (hhi : n ≤ 340) (h1 : 1 ≤ n) :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime := by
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
private theorem exists_block_341_350 (n : ℕ) (hlo : 341 ≤ n) (hhi : n ≤ 350) (h1 : 1 ≤ n) :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime := by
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

private theorem exists_of_range (n : ℕ) (hn : 200 < n) (hN : n ≤ 350) (h1 : 1 ≤ n) :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime := by
  have hlo : 201 ≤ n := Nat.succ_le_of_lt hn
  have hhi : n ≤ 350 := hN
  rcases Nat.lt_or_ge n 221 with hcut221 | hcut221
  · exact exists_block_201_220 n hlo (Nat.lt_succ_iff.mp hcut221) h1
  rcases Nat.lt_or_ge n 241 with hcut241 | hcut241
  · exact exists_block_221_240 n hcut221 (Nat.lt_succ_iff.mp hcut241) h1
  rcases Nat.lt_or_ge n 261 with hcut261 | hcut261
  · exact exists_block_241_260 n hcut241 (Nat.lt_succ_iff.mp hcut261) h1
  rcases Nat.lt_or_ge n 281 with hcut281 | hcut281
  · exact exists_block_261_280 n hcut261 (Nat.lt_succ_iff.mp hcut281) h1
  rcases Nat.lt_or_ge n 301 with hcut301 | hcut301
  · exact exists_block_281_300 n hcut281 (Nat.lt_succ_iff.mp hcut301) h1
  rcases Nat.lt_or_ge n 321 with hcut321 | hcut321
  · exact exists_block_301_320 n hcut301 (Nat.lt_succ_iff.mp hcut321) h1
  rcases Nat.lt_or_ge n 341 with hcut341 | hcut341
  · exact exists_block_321_340 n hcut321 (Nat.lt_succ_iff.mp hcut341) h1
  exact exists_block_341_350 n hcut341 hhi h1

def H1 : Prop :=
  ∀ n : ℕ, 200 < n → n ≤ 350 → 1 ≤ n →
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime

def H2 : Prop :=
  ∀ n : ℕ, 350 < n → 1 ≤ n →
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime

theorem H1_holds : H1 := by
  intro n hn hN h1
  exact exists_of_range n hn hN h1

theorem main : H1 → H2 → OMA.R_oeis_a249112_R1.H2 := by
  intro h1 h2 n hn hle
  rcases Nat.lt_or_ge 350 n with h | h
  · exact h2 n h hle
  · exact h1 n hn h hle

end OMA.R_oeis_a249112_R1_H2_R1

