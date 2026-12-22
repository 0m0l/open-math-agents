import OMAReductions.R_oeis_a254688_R1
import Mathlib

/-
  Every n with 200 < n ≤ 350 is the average of a prime pair whose gap plus one is
  also prime. The leftover is the same claim for every n > 350.
-/

namespace OMA.R_oeis_a254688_R1_H2_R1

private theorem prime_3 : Nat.Prime 3 := by norm_num
private theorem prime_5 : Nat.Prime 5 := by norm_num
private theorem prime_7 : Nat.Prime 7 := by norm_num
private theorem prime_11 : Nat.Prime 11 := by norm_num
private theorem prime_13 : Nat.Prime 13 := by norm_num
private theorem prime_17 : Nat.Prime 17 := by norm_num
private theorem prime_19 : Nat.Prime 19 := by norm_num
private theorem prime_23 : Nat.Prime 23 := by norm_num
private theorem prime_29 : Nat.Prime 29 := by norm_num
private theorem prime_31 : Nat.Prime 31 := by norm_num
private theorem prime_37 : Nat.Prime 37 := by norm_num
private theorem prime_41 : Nat.Prime 41 := by norm_num
private theorem prime_43 : Nat.Prime 43 := by norm_num
private theorem prime_47 : Nat.Prime 47 := by norm_num
private theorem prime_53 : Nat.Prime 53 := by norm_num
private theorem prime_59 : Nat.Prime 59 := by norm_num
private theorem prime_61 : Nat.Prime 61 := by norm_num
private theorem prime_67 : Nat.Prime 67 := by norm_num
private theorem prime_71 : Nat.Prime 71 := by norm_num
private theorem prime_79 : Nat.Prime 79 := by norm_num
private theorem prime_109 : Nat.Prime 109 := by norm_num
private theorem prime_127 : Nat.Prime 127 := by norm_num
private theorem prime_131 : Nat.Prime 131 := by norm_num
private theorem prime_139 : Nat.Prime 139 := by norm_num
private theorem prime_151 : Nat.Prime 151 := by norm_num
private theorem prime_269 : Nat.Prime 269 := by norm_num
private theorem prime_271 : Nat.Prime 271 := by norm_num
private theorem prime_277 : Nat.Prime 277 := by norm_num
private theorem prime_317 : Nat.Prime 317 := by norm_num
private theorem prime_331 : Nat.Prime 331 := by norm_num
private theorem prime_347 : Nat.Prime 347 := by norm_num
private theorem prime_349 : Nat.Prime 349 := by norm_num
private theorem prime_353 : Nat.Prime 353 := by norm_num
private theorem prime_359 : Nat.Prime 359 := by norm_num
private theorem prime_367 : Nat.Prime 367 := by norm_num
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
private theorem prime_443 : Nat.Prime 443 := by norm_num
private theorem prime_449 : Nat.Prime 449 := by norm_num
private theorem prime_457 : Nat.Prime 457 := by norm_num
private theorem prime_461 : Nat.Prime 461 := by norm_num
private theorem prime_463 : Nat.Prime 463 := by norm_num
private theorem prime_467 : Nat.Prime 467 := by norm_num
private theorem prime_479 : Nat.Prime 479 := by norm_num
private theorem prime_487 : Nat.Prime 487 := by norm_num
private theorem prime_491 : Nat.Prime 491 := by norm_num
private theorem prime_499 : Nat.Prime 499 := by norm_num
private theorem prime_503 : Nat.Prime 503 := by norm_num
private theorem prime_509 : Nat.Prime 509 := by norm_num
private theorem prime_521 : Nat.Prime 521 := by norm_num
private theorem prime_523 : Nat.Prime 523 := by norm_num
private theorem prime_541 : Nat.Prime 541 := by norm_num
private theorem prime_547 : Nat.Prime 547 := by norm_num
private theorem prime_557 : Nat.Prime 557 := by norm_num
private theorem prime_563 : Nat.Prime 563 := by norm_num
private theorem prime_569 : Nat.Prime 569 := by norm_num
private theorem prime_571 : Nat.Prime 571 := by norm_num
private theorem prime_577 : Nat.Prime 577 := by norm_num
private theorem prime_587 : Nat.Prime 587 := by norm_num
private theorem prime_593 : Nat.Prime 593 := by norm_num
private theorem prime_599 : Nat.Prime 599 := by norm_num
private theorem prime_601 : Nat.Prime 601 := by norm_num
private theorem prime_607 : Nat.Prime 607 := by norm_num
private theorem prime_613 : Nat.Prime 613 := by norm_num
private theorem prime_617 : Nat.Prime 617 := by norm_num
private theorem prime_619 : Nat.Prime 619 := by norm_num
private theorem prime_631 : Nat.Prime 631 := by norm_num
private theorem prime_641 : Nat.Prime 641 := by norm_num
private theorem prime_643 : Nat.Prime 643 := by norm_num
private theorem prime_647 : Nat.Prime 647 := by norm_num
private theorem prime_653 : Nat.Prime 653 := by norm_num
private theorem prime_659 : Nat.Prime 659 := by norm_num
private theorem prime_661 : Nat.Prime 661 := by norm_num
private theorem prime_673 : Nat.Prime 673 := by norm_num
private theorem prime_677 : Nat.Prime 677 := by norm_num
private theorem prime_683 : Nat.Prime 683 := by norm_num

private theorem exists_201 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 201 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨43, 359, prime_43, prime_359, by decide, by decide, prime_317⟩
private theorem exists_202 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 202 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨37, 367, prime_37, prime_367, by decide, by decide, prime_331⟩
private theorem exists_203 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 203 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨5, 401, prime_5, prime_401, by decide, by decide, prime_397⟩
private theorem exists_204 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 204 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨139, 269, prime_139, prime_269, by decide, by decide, prime_131⟩
private theorem exists_205 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 205 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨31, 379, prime_31, prime_379, by decide, by decide, prime_349⟩
private theorem exists_206 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 206 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨23, 389, prime_23, prime_389, by decide, by decide, prime_367⟩
private theorem exists_207 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 207 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨13, 401, prime_13, prime_401, by decide, by decide, prime_389⟩
private theorem exists_208 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 208 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨19, 397, prime_19, prime_397, by decide, by decide, prime_379⟩
private theorem exists_209 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 209 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨71, 347, prime_71, prime_347, by decide, by decide, prime_277⟩
private theorem exists_210 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 210 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨19, 401, prime_19, prime_401, by decide, by decide, prime_383⟩
private theorem exists_211 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 211 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨13, 409, prime_13, prime_409, by decide, by decide, prime_397⟩
private theorem exists_212 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 212 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨3, 421, prime_3, prime_421, by decide, by decide, prime_419⟩
private theorem exists_213 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 213 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨37, 389, prime_37, prime_389, by decide, by decide, prime_353⟩
private theorem exists_214 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 214 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨31, 397, prime_31, prime_397, by decide, by decide, prime_367⟩
private theorem exists_215 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 215 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨11, 419, prime_11, prime_419, by decide, by decide, prime_409⟩
private theorem exists_216 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 216 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨43, 389, prime_43, prime_389, by decide, by decide, prime_347⟩
private theorem exists_217 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 217 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨13, 421, prime_13, prime_421, by decide, by decide, prime_409⟩
private theorem exists_218 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 218 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨3, 433, prime_3, prime_433, by decide, by decide, prime_431⟩
private theorem exists_219 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 219 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨19, 419, prime_19, prime_419, by decide, by decide, prime_401⟩
private theorem exists_220 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 220 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨31, 409, prime_31, prime_409, by decide, by decide, prime_379⟩
private theorem exists_221 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 221 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨11, 431, prime_11, prime_431, by decide, by decide, prime_421⟩
private theorem exists_222 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 222 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨13, 431, prime_13, prime_431, by decide, by decide, prime_419⟩
private theorem exists_223 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 223 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨7, 439, prime_7, prime_439, by decide, by decide, prime_433⟩
private theorem exists_224 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 224 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨5, 443, prime_5, prime_443, by decide, by decide, prime_439⟩
private theorem exists_225 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 225 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨31, 419, prime_31, prime_419, by decide, by decide, prime_389⟩
private theorem exists_226 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 226 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨43, 409, prime_43, prime_409, by decide, by decide, prime_367⟩
private theorem exists_227 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 227 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨11, 443, prime_11, prime_443, by decide, by decide, prime_433⟩
private theorem exists_228 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 228 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨7, 449, prime_7, prime_449, by decide, by decide, prime_443⟩
private theorem exists_229 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 229 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨19, 439, prime_19, prime_439, by decide, by decide, prime_421⟩
private theorem exists_230 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 230 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨11, 449, prime_11, prime_449, by decide, by decide, prime_439⟩
private theorem exists_231 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 231 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨31, 431, prime_31, prime_431, by decide, by decide, prime_401⟩
private theorem exists_232 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 232 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨43, 421, prime_43, prime_421, by decide, by decide, prime_379⟩
private theorem exists_233 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 233 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨3, 463, prime_3, prime_463, by decide, by decide, prime_461⟩
private theorem exists_234 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 234 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨19, 449, prime_19, prime_449, by decide, by decide, prime_431⟩
private theorem exists_235 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 235 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨7, 463, prime_7, prime_463, by decide, by decide, prime_457⟩
private theorem exists_236 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 236 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨5, 467, prime_5, prime_467, by decide, by decide, prime_463⟩
private theorem exists_237 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 237 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨7, 467, prime_7, prime_467, by decide, by decide, prime_461⟩
private theorem exists_238 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 238 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨19, 457, prime_19, prime_457, by decide, by decide, prime_439⟩
private theorem exists_239 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 239 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨11, 467, prime_11, prime_467, by decide, by decide, prime_457⟩
private theorem exists_240 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 240 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨19, 461, prime_19, prime_461, by decide, by decide, prime_443⟩
private theorem exists_241 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 241 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨43, 439, prime_43, prime_439, by decide, by decide, prime_397⟩
private theorem exists_242 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 242 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨23, 461, prime_23, prime_461, by decide, by decide, prime_439⟩
private theorem exists_243 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 243 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨19, 467, prime_19, prime_467, by decide, by decide, prime_449⟩
private theorem exists_244 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 244 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨79, 409, prime_79, prime_409, by decide, by decide, prime_331⟩
private theorem exists_245 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 245 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨29, 461, prime_29, prime_461, by decide, by decide, prime_433⟩
private theorem exists_246 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 246 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨13, 479, prime_13, prime_479, by decide, by decide, prime_467⟩
private theorem exists_247 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 247 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨31, 463, prime_31, prime_463, by decide, by decide, prime_433⟩
private theorem exists_248 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 248 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨5, 491, prime_5, prime_491, by decide, by decide, prime_487⟩
private theorem exists_249 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 249 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨19, 479, prime_19, prime_479, by decide, by decide, prime_461⟩
private theorem exists_250 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 250 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨61, 439, prime_61, prime_439, by decide, by decide, prime_379⟩
private theorem exists_251 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 251 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨23, 479, prime_23, prime_479, by decide, by decide, prime_457⟩
private theorem exists_252 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 252 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨13, 491, prime_13, prime_491, by decide, by decide, prime_479⟩
private theorem exists_253 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 253 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨43, 463, prime_43, prime_463, by decide, by decide, prime_421⟩
private theorem exists_254 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 254 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨5, 503, prime_5, prime_503, by decide, by decide, prime_499⟩
private theorem exists_255 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 255 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨31, 479, prime_31, prime_479, by decide, by decide, prime_449⟩
private theorem exists_256 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 256 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨13, 499, prime_13, prime_499, by decide, by decide, prime_487⟩
private theorem exists_257 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 257 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨47, 467, prime_47, prime_467, by decide, by decide, prime_421⟩
private theorem exists_258 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 258 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨7, 509, prime_7, prime_509, by decide, by decide, prime_503⟩
private theorem exists_259 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 259 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨31, 487, prime_31, prime_487, by decide, by decide, prime_457⟩
private theorem exists_260 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 260 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨11, 509, prime_11, prime_509, by decide, by decide, prime_499⟩
private theorem exists_261 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 261 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨31, 491, prime_31, prime_491, by decide, by decide, prime_461⟩
private theorem exists_262 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 262 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨127, 397, prime_127, prime_397, by decide, by decide, prime_271⟩
private theorem exists_263 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 263 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨3, 523, prime_3, prime_523, by decide, by decide, prime_521⟩
private theorem exists_264 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 264 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨19, 509, prime_19, prime_509, by decide, by decide, prime_491⟩
private theorem exists_265 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 265 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨67, 463, prime_67, prime_463, by decide, by decide, prime_397⟩
private theorem exists_266 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 266 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨23, 509, prime_23, prime_509, by decide, by decide, prime_487⟩
private theorem exists_267 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 267 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨13, 521, prime_13, prime_521, by decide, by decide, prime_509⟩
private theorem exists_268 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 268 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨37, 499, prime_37, prime_499, by decide, by decide, prime_463⟩
private theorem exists_269 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 269 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨59, 479, prime_59, prime_479, by decide, by decide, prime_421⟩
private theorem exists_270 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 270 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨19, 521, prime_19, prime_521, by decide, by decide, prime_503⟩
private theorem exists_271 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 271 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨43, 499, prime_43, prime_499, by decide, by decide, prime_457⟩
private theorem exists_272 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 272 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨23, 521, prime_23, prime_521, by decide, by decide, prime_499⟩
private theorem exists_273 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 273 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨43, 503, prime_43, prime_503, by decide, by decide, prime_461⟩
private theorem exists_274 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 274 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨109, 439, prime_109, prime_439, by decide, by decide, prime_331⟩
private theorem exists_275 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 275 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨47, 503, prime_47, prime_503, by decide, by decide, prime_457⟩
private theorem exists_276 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 276 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨31, 521, prime_31, prime_521, by decide, by decide, prime_491⟩
private theorem exists_277 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 277 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨7, 547, prime_7, prime_547, by decide, by decide, prime_541⟩
private theorem exists_278 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 278 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨47, 509, prime_47, prime_509, by decide, by decide, prime_463⟩
private theorem exists_279 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 279 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨79, 479, prime_79, prime_479, by decide, by decide, prime_401⟩
private theorem exists_280 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 280 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨19, 541, prime_19, prime_541, by decide, by decide, prime_523⟩
private theorem exists_281 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 281 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨53, 509, prime_53, prime_509, by decide, by decide, prime_457⟩
private theorem exists_282 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 282 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨43, 521, prime_43, prime_521, by decide, by decide, prime_479⟩
private theorem exists_283 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 283 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨67, 499, prime_67, prime_499, by decide, by decide, prime_433⟩
private theorem exists_284 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 284 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨11, 557, prime_11, prime_557, by decide, by decide, prime_547⟩
private theorem exists_285 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 285 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨7, 563, prime_7, prime_563, by decide, by decide, prime_557⟩
private theorem exists_286 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 286 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨151, 421, prime_151, prime_421, by decide, by decide, prime_271⟩
private theorem exists_287 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 287 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨3, 571, prime_3, prime_571, by decide, by decide, prime_569⟩
private theorem exists_288 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 288 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨7, 569, prime_7, prime_569, by decide, by decide, prime_563⟩
private theorem exists_289 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 289 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨79, 499, prime_79, prime_499, by decide, by decide, prime_421⟩
private theorem exists_290 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 290 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨17, 563, prime_17, prime_563, by decide, by decide, prime_547⟩
private theorem exists_291 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 291 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨13, 569, prime_13, prime_569, by decide, by decide, prime_557⟩
private theorem exists_292 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 292 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨7, 577, prime_7, prime_577, by decide, by decide, prime_571⟩
private theorem exists_293 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 293 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨23, 563, prime_23, prime_563, by decide, by decide, prime_541⟩
private theorem exists_294 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 294 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨79, 509, prime_79, prime_509, by decide, by decide, prime_431⟩
private theorem exists_295 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 295 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨67, 523, prime_67, prime_523, by decide, by decide, prime_457⟩
private theorem exists_296 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 296 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨23, 569, prime_23, prime_569, by decide, by decide, prime_547⟩
private theorem exists_297 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 297 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨37, 557, prime_37, prime_557, by decide, by decide, prime_521⟩
private theorem exists_298 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 298 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨109, 487, prime_109, prime_487, by decide, by decide, prime_379⟩
private theorem exists_299 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 299 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨11, 587, prime_11, prime_587, by decide, by decide, prime_577⟩
private theorem exists_300 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 300 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨7, 593, prime_7, prime_593, by decide, by decide, prime_587⟩
private theorem exists_301 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 301 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨31, 571, prime_31, prime_571, by decide, by decide, prime_541⟩
private theorem exists_302 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 302 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨3, 601, prime_3, prime_601, by decide, by decide, prime_599⟩
private theorem exists_303 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 303 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨7, 599, prime_7, prime_599, by decide, by decide, prime_593⟩
private theorem exists_304 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 304 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨31, 577, prime_31, prime_577, by decide, by decide, prime_547⟩
private theorem exists_305 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 305 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨17, 593, prime_17, prime_593, by decide, by decide, prime_577⟩
private theorem exists_306 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 306 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨13, 599, prime_13, prime_599, by decide, by decide, prime_587⟩
private theorem exists_307 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 307 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨7, 607, prime_7, prime_607, by decide, by decide, prime_601⟩
private theorem exists_308 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 308 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨23, 593, prime_23, prime_593, by decide, by decide, prime_571⟩
private theorem exists_309 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 309 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨31, 587, prime_31, prime_587, by decide, by decide, prime_557⟩
private theorem exists_310 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 310 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨7, 613, prime_7, prime_613, by decide, by decide, prime_607⟩
private theorem exists_311 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 311 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨3, 619, prime_3, prime_619, by decide, by decide, prime_617⟩
private theorem exists_312 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 312 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨31, 593, prime_31, prime_593, by decide, by decide, prime_563⟩
private theorem exists_313 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 313 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨7, 619, prime_7, prime_619, by decide, by decide, prime_613⟩
private theorem exists_314 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 314 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨11, 617, prime_11, prime_617, by decide, by decide, prime_607⟩
private theorem exists_315 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 315 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨31, 599, prime_31, prime_599, by decide, by decide, prime_569⟩
private theorem exists_316 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 316 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨13, 619, prime_13, prime_619, by decide, by decide, prime_607⟩
private theorem exists_317 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 317 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨17, 617, prime_17, prime_617, by decide, by decide, prime_601⟩
private theorem exists_318 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 318 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨19, 617, prime_19, prime_617, by decide, by decide, prime_599⟩
private theorem exists_319 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 319 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨19, 619, prime_19, prime_619, by decide, by decide, prime_601⟩
private theorem exists_320 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 320 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨47, 593, prime_47, prime_593, by decide, by decide, prime_547⟩
private theorem exists_321 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 321 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨43, 599, prime_43, prime_599, by decide, by decide, prime_557⟩
private theorem exists_322 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 322 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨13, 631, prime_13, prime_631, by decide, by decide, prime_619⟩
private theorem exists_323 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 323 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨3, 643, prime_3, prime_643, by decide, by decide, prime_641⟩
private theorem exists_324 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 324 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨31, 617, prime_31, prime_617, by decide, by decide, prime_587⟩
private theorem exists_325 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 325 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨19, 631, prime_19, prime_631, by decide, by decide, prime_613⟩
private theorem exists_326 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 326 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨5, 647, prime_5, prime_647, by decide, by decide, prime_643⟩
private theorem exists_327 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 327 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨7, 647, prime_7, prime_647, by decide, by decide, prime_641⟩
private theorem exists_328 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 328 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨13, 643, prime_13, prime_643, by decide, by decide, prime_631⟩
private theorem exists_329 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 329 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨41, 617, prime_41, prime_617, by decide, by decide, prime_577⟩
private theorem exists_330 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 330 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨7, 653, prime_7, prime_653, by decide, by decide, prime_647⟩
private theorem exists_331 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 331 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨31, 631, prime_31, prime_631, by decide, by decide, prime_601⟩
private theorem exists_332 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 332 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨3, 661, prime_3, prime_661, by decide, by decide, prime_659⟩
private theorem exists_333 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 333 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨7, 659, prime_7, prime_659, by decide, by decide, prime_653⟩
private theorem exists_334 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 334 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨61, 607, prime_61, prime_607, by decide, by decide, prime_547⟩
private theorem exists_335 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 335 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨29, 641, prime_29, prime_641, by decide, by decide, prime_613⟩
private theorem exists_336 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 336 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨13, 659, prime_13, prime_659, by decide, by decide, prime_647⟩
private theorem exists_337 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 337 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨31, 643, prime_31, prime_643, by decide, by decide, prime_613⟩
private theorem exists_338 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 338 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨17, 659, prime_17, prime_659, by decide, by decide, prime_643⟩
private theorem exists_339 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 339 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨19, 659, prime_19, prime_659, by decide, by decide, prime_641⟩
private theorem exists_340 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 340 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨19, 661, prime_19, prime_661, by decide, by decide, prime_643⟩
private theorem exists_341 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 341 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨5, 677, prime_5, prime_677, by decide, by decide, prime_673⟩
private theorem exists_342 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 342 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨43, 641, prime_43, prime_641, by decide, by decide, prime_599⟩
private theorem exists_343 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 343 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨13, 673, prime_13, prime_673, by decide, by decide, prime_661⟩
private theorem exists_344 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 344 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨29, 659, prime_29, prime_659, by decide, by decide, prime_631⟩
private theorem exists_345 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 345 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨7, 683, prime_7, prime_683, by decide, by decide, prime_677⟩
private theorem exists_346 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 346 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨31, 661, prime_31, prime_661, by decide, by decide, prime_631⟩
private theorem exists_347 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 347 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨11, 683, prime_11, prime_683, by decide, by decide, prime_673⟩
private theorem exists_348 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 348 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨19, 677, prime_19, prime_677, by decide, by decide, prime_659⟩
private theorem exists_349 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 349 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨79, 619, prime_79, prime_619, by decide, by decide, prime_541⟩
private theorem exists_350 :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * 350 ∧
      (p₂ - p₁ + 1).Prime := by
  refine ⟨41, 659, prime_41, prime_659, by decide, by decide, prime_619⟩

private theorem exists_block_201_220 (n : ℕ) (hlo : 201 ≤ n) (hhi : n ≤ 220) (h1n : 1 ≤ n) (hnS : n ∉ ({1, 2, 3, 7, 19, 31, 139} : Finset ℕ)) :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * n ∧ (p₂ - p₁ + 1).Prime := by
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
private theorem exists_block_221_240 (n : ℕ) (hlo : 221 ≤ n) (hhi : n ≤ 240) (h1n : 1 ≤ n) (hnS : n ∉ ({1, 2, 3, 7, 19, 31, 139} : Finset ℕ)) :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * n ∧ (p₂ - p₁ + 1).Prime := by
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
private theorem exists_block_241_260 (n : ℕ) (hlo : 241 ≤ n) (hhi : n ≤ 260) (h1n : 1 ≤ n) (hnS : n ∉ ({1, 2, 3, 7, 19, 31, 139} : Finset ℕ)) :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * n ∧ (p₂ - p₁ + 1).Prime := by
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
private theorem exists_block_261_280 (n : ℕ) (hlo : 261 ≤ n) (hhi : n ≤ 280) (h1n : 1 ≤ n) (hnS : n ∉ ({1, 2, 3, 7, 19, 31, 139} : Finset ℕ)) :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * n ∧ (p₂ - p₁ + 1).Prime := by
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
private theorem exists_block_281_300 (n : ℕ) (hlo : 281 ≤ n) (hhi : n ≤ 300) (h1n : 1 ≤ n) (hnS : n ∉ ({1, 2, 3, 7, 19, 31, 139} : Finset ℕ)) :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * n ∧ (p₂ - p₁ + 1).Prime := by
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
private theorem exists_block_301_320 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 320) (h1n : 1 ≤ n) (hnS : n ∉ ({1, 2, 3, 7, 19, 31, 139} : Finset ℕ)) :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * n ∧ (p₂ - p₁ + 1).Prime := by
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
private theorem exists_block_321_340 (n : ℕ) (hlo : 321 ≤ n) (hhi : n ≤ 340) (h1n : 1 ≤ n) (hnS : n ∉ ({1, 2, 3, 7, 19, 31, 139} : Finset ℕ)) :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * n ∧ (p₂ - p₁ + 1).Prime := by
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
private theorem exists_block_341_350 (n : ℕ) (hlo : 341 ≤ n) (hhi : n ≤ 350) (h1n : 1 ≤ n) (hnS : n ∉ ({1, 2, 3, 7, 19, 31, 139} : Finset ℕ)) :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * n ∧ (p₂ - p₁ + 1).Prime := by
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

private theorem exists_of_range (n : ℕ) (hn : 200 < n) (hN : n ≤ 350) (h1n : 1 ≤ n) (hnS : n ∉ ({1, 2, 3, 7, 19, 31, 139} : Finset ℕ)) :
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * n ∧ (p₂ - p₁ + 1).Prime := by
  have hlo : 201 ≤ n := Nat.succ_le_of_lt hn
  have hhi : n ≤ 350 := hN
  rcases Nat.lt_or_ge n 221 with hcut221 | hcut221
  · exact exists_block_201_220 n hlo (Nat.lt_succ_iff.mp hcut221) h1n hnS
  rcases Nat.lt_or_ge n 241 with hcut241 | hcut241
  · exact exists_block_221_240 n hcut221 (Nat.lt_succ_iff.mp hcut241) h1n hnS
  rcases Nat.lt_or_ge n 261 with hcut261 | hcut261
  · exact exists_block_241_260 n hcut241 (Nat.lt_succ_iff.mp hcut261) h1n hnS
  rcases Nat.lt_or_ge n 281 with hcut281 | hcut281
  · exact exists_block_261_280 n hcut261 (Nat.lt_succ_iff.mp hcut281) h1n hnS
  rcases Nat.lt_or_ge n 301 with hcut301 | hcut301
  · exact exists_block_281_300 n hcut281 (Nat.lt_succ_iff.mp hcut301) h1n hnS
  rcases Nat.lt_or_ge n 321 with hcut321 | hcut321
  · exact exists_block_301_320 n hcut301 (Nat.lt_succ_iff.mp hcut321) h1n hnS
  rcases Nat.lt_or_ge n 341 with hcut341 | hcut341
  · exact exists_block_321_340 n hcut321 (Nat.lt_succ_iff.mp hcut341) h1n hnS
  exact exists_block_341_350 n hcut341 hhi h1n hnS

def H1 : Prop :=
  ∀ n : ℕ, 200 < n → n ≤ 350 → 1 ≤ n → n ∉ ({1, 2, 3, 7, 19, 31, 139} : Finset ℕ) →
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * n ∧ (p₂ - p₁ + 1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 350 < n → 1 ≤ n → n ∉ ({1, 2, 3, 7, 19, 31, 139} : Finset ℕ) →
    ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ < p₂ ∧ p₁ + p₂ = 2 * n ∧ (p₂ - p₁ + 1).Prime

theorem H1_holds : H1 := by
  intro n hn hN h1n hnS
  exact exists_of_range n hn hN h1n hnS

theorem main : H1 → H2 → OMA.R_oeis_a254688_R1.H2 := by
  intro h1 h2 n hn h1n hnS
  rcases Nat.lt_or_ge 350 n with h | h
  · exact h2 n h h1n hnS
  · exact h1 n hn h h1n hnS

end OMA.R_oeis_a254688_R1_H2_R1

