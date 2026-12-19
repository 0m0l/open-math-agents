import OMAReductions.R_oeis_a256119_R1
import Mathlib

/-
  Every n with 300 < n ≤ 450 has an explicit odd prime p and integer k
  such that 2 n = 2 p + k (3 k - 1). The leftover is the same claim for every n > 450.
-/

namespace OMA.R_oeis_a256119_R1_H2_R1

private theorem prime_47 : Nat.Prime 47 := by norm_num
private theorem odd_47 : Odd 47 := by decide
private theorem prime_79 : Nat.Prime 79 := by norm_num
private theorem odd_79 : Odd 79 := by decide
private theorem prime_83 : Nat.Prime 83 := by norm_num
private theorem odd_83 : Odd 83 := by decide
private theorem prime_89 : Nat.Prime 89 := by norm_num
private theorem odd_89 : Odd 89 := by decide
private theorem prime_97 : Nat.Prime 97 := by norm_num
private theorem odd_97 : Odd 97 := by decide
private theorem prime_233 : Nat.Prime 233 := by norm_num
private theorem odd_233 : Odd 233 := by decide
private theorem prime_251 : Nat.Prime 251 := by norm_num
private theorem odd_251 : Odd 251 := by decide
private theorem prime_257 : Nat.Prime 257 := by norm_num
private theorem odd_257 : Odd 257 := by decide
private theorem prime_269 : Nat.Prime 269 := by norm_num
private theorem odd_269 : Odd 269 := by decide
private theorem prime_271 : Nat.Prime 271 := by norm_num
private theorem odd_271 : Odd 271 := by decide
private theorem prime_281 : Nat.Prime 281 := by norm_num
private theorem odd_281 : Odd 281 := by decide
private theorem prime_283 : Nat.Prime 283 := by norm_num
private theorem odd_283 : Odd 283 := by decide
private theorem prime_293 : Nat.Prime 293 := by norm_num
private theorem odd_293 : Odd 293 := by decide
private theorem prime_307 : Nat.Prime 307 := by norm_num
private theorem odd_307 : Odd 307 := by decide
private theorem prime_311 : Nat.Prime 311 := by norm_num
private theorem odd_311 : Odd 311 := by decide
private theorem prime_313 : Nat.Prime 313 := by norm_num
private theorem odd_313 : Odd 313 := by decide
private theorem prime_317 : Nat.Prime 317 := by norm_num
private theorem odd_317 : Odd 317 := by decide
private theorem prime_331 : Nat.Prime 331 := by norm_num
private theorem odd_331 : Odd 331 := by decide
private theorem prime_337 : Nat.Prime 337 := by norm_num
private theorem odd_337 : Odd 337 := by decide
private theorem prime_347 : Nat.Prime 347 := by norm_num
private theorem odd_347 : Odd 347 := by decide
private theorem prime_349 : Nat.Prime 349 := by norm_num
private theorem odd_349 : Odd 349 := by decide
private theorem prime_353 : Nat.Prime 353 := by norm_num
private theorem odd_353 : Odd 353 := by decide
private theorem prime_359 : Nat.Prime 359 := by norm_num
private theorem odd_359 : Odd 359 := by decide
private theorem prime_367 : Nat.Prime 367 := by norm_num
private theorem odd_367 : Odd 367 := by decide
private theorem prime_373 : Nat.Prime 373 := by norm_num
private theorem odd_373 : Odd 373 := by decide
private theorem prime_379 : Nat.Prime 379 := by norm_num
private theorem odd_379 : Odd 379 := by decide
private theorem prime_383 : Nat.Prime 383 := by norm_num
private theorem odd_383 : Odd 383 := by decide
private theorem prime_389 : Nat.Prime 389 := by norm_num
private theorem odd_389 : Odd 389 := by decide
private theorem prime_397 : Nat.Prime 397 := by norm_num
private theorem odd_397 : Odd 397 := by decide
private theorem prime_401 : Nat.Prime 401 := by norm_num
private theorem odd_401 : Odd 401 := by decide
private theorem prime_409 : Nat.Prime 409 := by norm_num
private theorem odd_409 : Odd 409 := by decide
private theorem prime_419 : Nat.Prime 419 := by norm_num
private theorem odd_419 : Odd 419 := by decide
private theorem prime_421 : Nat.Prime 421 := by norm_num
private theorem odd_421 : Odd 421 := by decide
private theorem prime_431 : Nat.Prime 431 := by norm_num
private theorem odd_431 : Odd 431 := by decide
private theorem prime_433 : Nat.Prime 433 := by norm_num
private theorem odd_433 : Odd 433 := by decide
private theorem prime_439 : Nat.Prime 439 := by norm_num
private theorem odd_439 : Odd 439 := by decide
private theorem prime_443 : Nat.Prime 443 := by norm_num
private theorem odd_443 : Odd 443 := by decide
private theorem prime_449 : Nat.Prime 449 := by norm_num
private theorem odd_449 : Odd 449 := by decide

private theorem exists_301 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (301 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨79, Or.inr ⟨prime_79, odd_79⟩, (-12 : ℤ), by norm_num⟩
private theorem exists_302 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (302 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨251, Or.inr ⟨prime_251, odd_251⟩, (6 : ℤ), by norm_num⟩
private theorem exists_303 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (303 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨281, Or.inr ⟨prime_281, odd_281⟩, (4 : ℤ), by norm_num⟩
private theorem exists_304 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (304 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨269, Or.inr ⟨prime_269, odd_269⟩, (5 : ℤ), by norm_num⟩
private theorem exists_305 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (305 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨293, Or.inr ⟨prime_293, odd_293⟩, (3 : ℤ), by norm_num⟩
private theorem exists_306 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (306 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨271, Or.inr ⟨prime_271, odd_271⟩, (5 : ℤ), by norm_num⟩
private theorem exists_307 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (307 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨307, Or.inr ⟨prime_307, odd_307⟩, (0 : ℤ), by norm_num⟩
private theorem exists_308 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (308 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨307, Or.inr ⟨prime_307, odd_307⟩, (1 : ℤ), by norm_num⟩
private theorem exists_309 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (309 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨307, Or.inr ⟨prime_307, odd_307⟩, (-1 : ℤ), by norm_num⟩
private theorem exists_310 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (310 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨233, Or.inr ⟨prime_233, odd_233⟩, (-7 : ℤ), by norm_num⟩
private theorem exists_311 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (311 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨311, Or.inr ⟨prime_311, odd_311⟩, (0 : ℤ), by norm_num⟩
private theorem exists_312 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (312 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨311, Or.inr ⟨prime_311, odd_311⟩, (1 : ℤ), by norm_num⟩
private theorem exists_313 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (313 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨313, Or.inr ⟨prime_313, odd_313⟩, (0 : ℤ), by norm_num⟩
private theorem exists_314 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (314 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨313, Or.inr ⟨prime_313, odd_313⟩, (1 : ℤ), by norm_num⟩
private theorem exists_315 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (315 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨313, Or.inr ⟨prime_313, odd_313⟩, (-1 : ℤ), by norm_num⟩
private theorem exists_316 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (316 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨311, Or.inr ⟨prime_311, odd_311⟩, (2 : ℤ), by norm_num⟩
private theorem exists_317 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (317 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨317, Or.inr ⟨prime_317, odd_317⟩, (0 : ℤ), by norm_num⟩
private theorem exists_318 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (318 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨317, Or.inr ⟨prime_317, odd_317⟩, (1 : ℤ), by norm_num⟩
private theorem exists_319 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (319 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨317, Or.inr ⟨prime_317, odd_317⟩, (-1 : ℤ), by norm_num⟩
private theorem exists_320 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (320 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨313, Or.inr ⟨prime_313, odd_313⟩, (-2 : ℤ), by norm_num⟩
private theorem exists_321 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (321 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨281, Or.inr ⟨prime_281, odd_281⟩, (-5 : ℤ), by norm_num⟩
private theorem exists_322 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (322 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨317, Or.inr ⟨prime_317, odd_317⟩, (2 : ℤ), by norm_num⟩
private theorem exists_323 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (323 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨311, Or.inr ⟨prime_311, odd_311⟩, (3 : ℤ), by norm_num⟩
private theorem exists_324 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (324 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨317, Or.inr ⟨prime_317, odd_317⟩, (-2 : ℤ), by norm_num⟩
private theorem exists_325 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (325 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨313, Or.inr ⟨prime_313, odd_313⟩, (3 : ℤ), by norm_num⟩
private theorem exists_326 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (326 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨311, Or.inr ⟨prime_311, odd_311⟩, (-3 : ℤ), by norm_num⟩
private theorem exists_327 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (327 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨257, Or.inr ⟨prime_257, odd_257⟩, (7 : ℤ), by norm_num⟩
private theorem exists_328 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (328 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨313, Or.inr ⟨prime_313, odd_313⟩, (-3 : ℤ), by norm_num⟩
private theorem exists_329 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (329 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨317, Or.inr ⟨prime_317, odd_317⟩, (3 : ℤ), by norm_num⟩
private theorem exists_330 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (330 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨83, Or.inr ⟨prime_83, odd_83⟩, (13 : ℤ), by norm_num⟩
private theorem exists_331 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (331 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨331, Or.inr ⟨prime_331, odd_331⟩, (0 : ℤ), by norm_num⟩
private theorem exists_332 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (332 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨331, Or.inr ⟨prime_331, odd_331⟩, (1 : ℤ), by norm_num⟩
private theorem exists_333 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (333 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨331, Or.inr ⟨prime_331, odd_331⟩, (-1 : ℤ), by norm_num⟩
private theorem exists_334 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (334 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨283, Or.inr ⟨prime_283, odd_283⟩, (6 : ℤ), by norm_num⟩
private theorem exists_335 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (335 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨313, Or.inr ⟨prime_313, odd_313⟩, (4 : ℤ), by norm_num⟩
private theorem exists_336 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (336 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨331, Or.inr ⟨prime_331, odd_331⟩, (2 : ℤ), by norm_num⟩
private theorem exists_337 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (337 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨337, Or.inr ⟨prime_337, odd_337⟩, (0 : ℤ), by norm_num⟩
private theorem exists_338 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (338 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨337, Or.inr ⟨prime_337, odd_337⟩, (1 : ℤ), by norm_num⟩
private theorem exists_339 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (339 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨337, Or.inr ⟨prime_337, odd_337⟩, (-1 : ℤ), by norm_num⟩
private theorem exists_340 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (340 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨283, Or.inr ⟨prime_283, odd_283⟩, (-6 : ℤ), by norm_num⟩
private theorem exists_341 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (341 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨271, Or.inr ⟨prime_271, odd_271⟩, (7 : ℤ), by norm_num⟩
private theorem exists_342 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (342 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨337, Or.inr ⟨prime_337, odd_337⟩, (2 : ℤ), by norm_num⟩
private theorem exists_343 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (343 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨331, Or.inr ⟨prime_331, odd_331⟩, (3 : ℤ), by norm_num⟩
private theorem exists_344 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (344 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨337, Or.inr ⟨prime_337, odd_337⟩, (-2 : ℤ), by norm_num⟩
private theorem exists_345 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (345 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨0, Or.inl rfl, (-15 : ℤ), by norm_num⟩
private theorem exists_346 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (346 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨331, Or.inr ⟨prime_331, odd_331⟩, (-3 : ℤ), by norm_num⟩
private theorem exists_347 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (347 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨347, Or.inr ⟨prime_347, odd_347⟩, (0 : ℤ), by norm_num⟩
private theorem exists_348 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (348 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨347, Or.inr ⟨prime_347, odd_347⟩, (1 : ℤ), by norm_num⟩
private theorem exists_349 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (349 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨349, Or.inr ⟨prime_349, odd_349⟩, (0 : ℤ), by norm_num⟩
private theorem exists_350 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (350 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨349, Or.inr ⟨prime_349, odd_349⟩, (1 : ℤ), by norm_num⟩
private theorem exists_351 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (351 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨349, Or.inr ⟨prime_349, odd_349⟩, (-1 : ℤ), by norm_num⟩
private theorem exists_352 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (352 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨347, Or.inr ⟨prime_347, odd_347⟩, (2 : ℤ), by norm_num⟩
private theorem exists_353 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (353 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨353, Or.inr ⟨prime_353, odd_353⟩, (0 : ℤ), by norm_num⟩
private theorem exists_354 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (354 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨353, Or.inr ⟨prime_353, odd_353⟩, (1 : ℤ), by norm_num⟩
private theorem exists_355 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (355 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨353, Or.inr ⟨prime_353, odd_353⟩, (-1 : ℤ), by norm_num⟩
private theorem exists_356 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (356 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨349, Or.inr ⟨prime_349, odd_349⟩, (-2 : ℤ), by norm_num⟩
private theorem exists_357 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (357 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨331, Or.inr ⟨prime_331, odd_331⟩, (-4 : ℤ), by norm_num⟩
private theorem exists_358 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (358 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨353, Or.inr ⟨prime_353, odd_353⟩, (2 : ℤ), by norm_num⟩
private theorem exists_359 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (359 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨359, Or.inr ⟨prime_359, odd_359⟩, (0 : ℤ), by norm_num⟩
private theorem exists_360 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (360 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨359, Or.inr ⟨prime_359, odd_359⟩, (1 : ℤ), by norm_num⟩
private theorem exists_361 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (361 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨359, Or.inr ⟨prime_359, odd_359⟩, (-1 : ℤ), by norm_num⟩
private theorem exists_362 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (362 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨347, Or.inr ⟨prime_347, odd_347⟩, (-3 : ℤ), by norm_num⟩
private theorem exists_363 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (363 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨337, Or.inr ⟨prime_337, odd_337⟩, (-4 : ℤ), by norm_num⟩
private theorem exists_364 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (364 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨359, Or.inr ⟨prime_359, odd_359⟩, (2 : ℤ), by norm_num⟩
private theorem exists_365 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (365 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨353, Or.inr ⟨prime_353, odd_353⟩, (3 : ℤ), by norm_num⟩
private theorem exists_366 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (366 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨359, Or.inr ⟨prime_359, odd_359⟩, (-2 : ℤ), by norm_num⟩
private theorem exists_367 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (367 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨367, Or.inr ⟨prime_367, odd_367⟩, (0 : ℤ), by norm_num⟩
private theorem exists_368 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (368 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨367, Or.inr ⟨prime_367, odd_367⟩, (1 : ℤ), by norm_num⟩
private theorem exists_369 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (369 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨367, Or.inr ⟨prime_367, odd_367⟩, (-1 : ℤ), by norm_num⟩
private theorem exists_370 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (370 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨313, Or.inr ⟨prime_313, odd_313⟩, (-6 : ℤ), by norm_num⟩
private theorem exists_371 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (371 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨359, Or.inr ⟨prime_359, odd_359⟩, (3 : ℤ), by norm_num⟩
private theorem exists_372 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (372 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨367, Or.inr ⟨prime_367, odd_367⟩, (2 : ℤ), by norm_num⟩
private theorem exists_373 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (373 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨373, Or.inr ⟨prime_373, odd_373⟩, (0 : ℤ), by norm_num⟩
private theorem exists_374 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (374 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨373, Or.inr ⟨prime_373, odd_373⟩, (1 : ℤ), by norm_num⟩
private theorem exists_375 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (375 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨373, Or.inr ⟨prime_373, odd_373⟩, (-1 : ℤ), by norm_num⟩
private theorem exists_376 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (376 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨89, Or.inr ⟨prime_89, odd_89⟩, (14 : ℤ), by norm_num⟩
private theorem exists_377 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (377 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨337, Or.inr ⟨prime_337, odd_337⟩, (-5 : ℤ), by norm_num⟩
private theorem exists_378 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (378 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨373, Or.inr ⟨prime_373, odd_373⟩, (2 : ℤ), by norm_num⟩
private theorem exists_379 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (379 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨379, Or.inr ⟨prime_379, odd_379⟩, (0 : ℤ), by norm_num⟩
private theorem exists_380 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (380 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨379, Or.inr ⟨prime_379, odd_379⟩, (1 : ℤ), by norm_num⟩
private theorem exists_381 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (381 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨379, Or.inr ⟨prime_379, odd_379⟩, (-1 : ℤ), by norm_num⟩
private theorem exists_382 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (382 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨367, Or.inr ⟨prime_367, odd_367⟩, (-3 : ℤ), by norm_num⟩
private theorem exists_383 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (383 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨383, Or.inr ⟨prime_383, odd_383⟩, (0 : ℤ), by norm_num⟩
private theorem exists_384 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (384 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨383, Or.inr ⟨prime_383, odd_383⟩, (1 : ℤ), by norm_num⟩
private theorem exists_385 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (385 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨383, Or.inr ⟨prime_383, odd_383⟩, (-1 : ℤ), by norm_num⟩
private theorem exists_386 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (386 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨379, Or.inr ⟨prime_379, odd_379⟩, (-2 : ℤ), by norm_num⟩
private theorem exists_387 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (387 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨347, Or.inr ⟨prime_347, odd_347⟩, (-5 : ℤ), by norm_num⟩
private theorem exists_388 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (388 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨383, Or.inr ⟨prime_383, odd_383⟩, (2 : ℤ), by norm_num⟩
private theorem exists_389 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (389 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨389, Or.inr ⟨prime_389, odd_389⟩, (0 : ℤ), by norm_num⟩
private theorem exists_390 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (390 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨389, Or.inr ⟨prime_389, odd_389⟩, (1 : ℤ), by norm_num⟩
private theorem exists_391 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (391 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨389, Or.inr ⟨prime_389, odd_389⟩, (-1 : ℤ), by norm_num⟩
private theorem exists_392 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (392 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨47, Or.inr ⟨prime_47, odd_47⟩, (-15 : ℤ), by norm_num⟩
private theorem exists_393 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (393 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨367, Or.inr ⟨prime_367, odd_367⟩, (-4 : ℤ), by norm_num⟩
private theorem exists_394 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (394 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨389, Or.inr ⟨prime_389, odd_389⟩, (2 : ℤ), by norm_num⟩
private theorem exists_395 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (395 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨383, Or.inr ⟨prime_383, odd_383⟩, (3 : ℤ), by norm_num⟩
private theorem exists_396 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (396 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨389, Or.inr ⟨prime_389, odd_389⟩, (-2 : ℤ), by norm_num⟩
private theorem exists_397 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (397 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨397, Or.inr ⟨prime_397, odd_397⟩, (0 : ℤ), by norm_num⟩
private theorem exists_398 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (398 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨397, Or.inr ⟨prime_397, odd_397⟩, (1 : ℤ), by norm_num⟩
private theorem exists_399 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (399 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨397, Or.inr ⟨prime_397, odd_397⟩, (-1 : ℤ), by norm_num⟩
private theorem exists_400 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (400 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨349, Or.inr ⟨prime_349, odd_349⟩, (6 : ℤ), by norm_num⟩
private theorem exists_401 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (401 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨401, Or.inr ⟨prime_401, odd_401⟩, (0 : ℤ), by norm_num⟩
private theorem exists_402 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (402 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨401, Or.inr ⟨prime_401, odd_401⟩, (1 : ℤ), by norm_num⟩
private theorem exists_403 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (403 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨401, Or.inr ⟨prime_401, odd_401⟩, (-1 : ℤ), by norm_num⟩
private theorem exists_404 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (404 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨397, Or.inr ⟨prime_397, odd_397⟩, (-2 : ℤ), by norm_num⟩
private theorem exists_405 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (405 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨383, Or.inr ⟨prime_383, odd_383⟩, (4 : ℤ), by norm_num⟩
private theorem exists_406 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (406 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨401, Or.inr ⟨prime_401, odd_401⟩, (2 : ℤ), by norm_num⟩
private theorem exists_407 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (407 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨367, Or.inr ⟨prime_367, odd_367⟩, (-5 : ℤ), by norm_num⟩
private theorem exists_408 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (408 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨401, Or.inr ⟨prime_401, odd_401⟩, (-2 : ℤ), by norm_num⟩
private theorem exists_409 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (409 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨409, Or.inr ⟨prime_409, odd_409⟩, (0 : ℤ), by norm_num⟩
private theorem exists_410 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (410 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨409, Or.inr ⟨prime_409, odd_409⟩, (1 : ℤ), by norm_num⟩
private theorem exists_411 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (411 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨409, Or.inr ⟨prime_409, odd_409⟩, (-1 : ℤ), by norm_num⟩
private theorem exists_412 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (412 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨397, Or.inr ⟨prime_397, odd_397⟩, (-3 : ℤ), by norm_num⟩
private theorem exists_413 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (413 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨401, Or.inr ⟨prime_401, odd_401⟩, (3 : ℤ), by norm_num⟩
private theorem exists_414 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (414 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨409, Or.inr ⟨prime_409, odd_409⟩, (2 : ℤ), by norm_num⟩
private theorem exists_415 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (415 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨389, Or.inr ⟨prime_389, odd_389⟩, (-4 : ℤ), by norm_num⟩
private theorem exists_416 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (416 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨409, Or.inr ⟨prime_409, odd_409⟩, (-2 : ℤ), by norm_num⟩
private theorem exists_417 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (417 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨347, Or.inr ⟨prime_347, odd_347⟩, (7 : ℤ), by norm_num⟩
private theorem exists_418 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (418 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨383, Or.inr ⟨prime_383, odd_383⟩, (5 : ℤ), by norm_num⟩
private theorem exists_419 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (419 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨419, Or.inr ⟨prime_419, odd_419⟩, (0 : ℤ), by norm_num⟩
private theorem exists_420 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (420 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨419, Or.inr ⟨prime_419, odd_419⟩, (1 : ℤ), by norm_num⟩
private theorem exists_421 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (421 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨421, Or.inr ⟨prime_421, odd_421⟩, (0 : ℤ), by norm_num⟩
private theorem exists_422 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (422 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨421, Or.inr ⟨prime_421, odd_421⟩, (1 : ℤ), by norm_num⟩
private theorem exists_423 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (423 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨421, Or.inr ⟨prime_421, odd_421⟩, (-1 : ℤ), by norm_num⟩
private theorem exists_424 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (424 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨419, Or.inr ⟨prime_419, odd_419⟩, (2 : ℤ), by norm_num⟩
private theorem exists_425 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (425 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨0, Or.inl rfl, (17 : ℤ), by norm_num⟩
private theorem exists_426 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (426 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨421, Or.inr ⟨prime_421, odd_421⟩, (2 : ℤ), by norm_num⟩
private theorem exists_427 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (427 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨401, Or.inr ⟨prime_401, odd_401⟩, (-4 : ℤ), by norm_num⟩
private theorem exists_428 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (428 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨421, Or.inr ⟨prime_421, odd_421⟩, (-2 : ℤ), by norm_num⟩
private theorem exists_429 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (429 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨389, Or.inr ⟨prime_389, odd_389⟩, (-5 : ℤ), by norm_num⟩
private theorem exists_430 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (430 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨379, Or.inr ⟨prime_379, odd_379⟩, (6 : ℤ), by norm_num⟩
private theorem exists_431 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (431 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨431, Or.inr ⟨prime_431, odd_431⟩, (0 : ℤ), by norm_num⟩
private theorem exists_432 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (432 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨431, Or.inr ⟨prime_431, odd_431⟩, (1 : ℤ), by norm_num⟩
private theorem exists_433 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (433 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨433, Or.inr ⟨prime_433, odd_433⟩, (0 : ℤ), by norm_num⟩
private theorem exists_434 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (434 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨433, Or.inr ⟨prime_433, odd_433⟩, (1 : ℤ), by norm_num⟩
private theorem exists_435 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (435 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨433, Or.inr ⟨prime_433, odd_433⟩, (-1 : ℤ), by norm_num⟩
private theorem exists_436 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (436 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨431, Or.inr ⟨prime_431, odd_431⟩, (2 : ℤ), by norm_num⟩
private theorem exists_437 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (437 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨397, Or.inr ⟨prime_397, odd_397⟩, (-5 : ℤ), by norm_num⟩
private theorem exists_438 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (438 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨433, Or.inr ⟨prime_433, odd_433⟩, (2 : ℤ), by norm_num⟩
private theorem exists_439 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (439 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨439, Or.inr ⟨prime_439, odd_439⟩, (0 : ℤ), by norm_num⟩
private theorem exists_440 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (440 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨439, Or.inr ⟨prime_439, odd_439⟩, (1 : ℤ), by norm_num⟩
private theorem exists_441 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (441 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨439, Or.inr ⟨prime_439, odd_439⟩, (-1 : ℤ), by norm_num⟩
private theorem exists_442 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (442 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨97, Or.inr ⟨prime_97, odd_97⟩, (-15 : ℤ), by norm_num⟩
private theorem exists_443 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (443 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨443, Or.inr ⟨prime_443, odd_443⟩, (0 : ℤ), by norm_num⟩
private theorem exists_444 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (444 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨443, Or.inr ⟨prime_443, odd_443⟩, (1 : ℤ), by norm_num⟩
private theorem exists_445 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (445 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨443, Or.inr ⟨prime_443, odd_443⟩, (-1 : ℤ), by norm_num⟩
private theorem exists_446 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (446 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨439, Or.inr ⟨prime_439, odd_439⟩, (-2 : ℤ), by norm_num⟩
private theorem exists_447 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (447 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨421, Or.inr ⟨prime_421, odd_421⟩, (-4 : ℤ), by norm_num⟩
private theorem exists_448 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (448 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨443, Or.inr ⟨prime_443, odd_443⟩, (2 : ℤ), by norm_num⟩
private theorem exists_449 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (449 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨449, Or.inr ⟨prime_449, odd_449⟩, (0 : ℤ), by norm_num⟩
private theorem exists_450 :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (450 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨449, Or.inr ⟨prime_449, odd_449⟩, (1 : ℤ), by norm_num⟩

private theorem exists_block_301_320 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 320) :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (n : ℤ) = 2 * p + k * (3 * k - 1) := by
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
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (n : ℤ) = 2 * p + k * (3 * k - 1) := by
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
private theorem exists_block_341_360 (n : ℕ) (hlo : 341 ≤ n) (hhi : n ≤ 360) :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (n : ℤ) = 2 * p + k * (3 * k - 1) := by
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
private theorem exists_block_361_380 (n : ℕ) (hlo : 361 ≤ n) (hhi : n ≤ 380) :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (n : ℤ) = 2 * p + k * (3 * k - 1) := by
  interval_cases n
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
private theorem exists_block_381_400 (n : ℕ) (hlo : 381 ≤ n) (hhi : n ≤ 400) :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (n : ℤ) = 2 * p + k * (3 * k - 1) := by
  interval_cases n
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
private theorem exists_block_401_420 (n : ℕ) (hlo : 401 ≤ n) (hhi : n ≤ 420) :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (n : ℤ) = 2 * p + k * (3 * k - 1) := by
  interval_cases n
  · exact exists_401
  · exact exists_402
  · exact exists_403
  · exact exists_404
  · exact exists_405
  · exact exists_406
  · exact exists_407
  · exact exists_408
  · exact exists_409
  · exact exists_410
  · exact exists_411
  · exact exists_412
  · exact exists_413
  · exact exists_414
  · exact exists_415
  · exact exists_416
  · exact exists_417
  · exact exists_418
  · exact exists_419
  · exact exists_420
private theorem exists_block_421_440 (n : ℕ) (hlo : 421 ≤ n) (hhi : n ≤ 440) :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (n : ℤ) = 2 * p + k * (3 * k - 1) := by
  interval_cases n
  · exact exists_421
  · exact exists_422
  · exact exists_423
  · exact exists_424
  · exact exists_425
  · exact exists_426
  · exact exists_427
  · exact exists_428
  · exact exists_429
  · exact exists_430
  · exact exists_431
  · exact exists_432
  · exact exists_433
  · exact exists_434
  · exact exists_435
  · exact exists_436
  · exact exists_437
  · exact exists_438
  · exact exists_439
  · exact exists_440
private theorem exists_block_441_450 (n : ℕ) (hlo : 441 ≤ n) (hhi : n ≤ 450) :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (n : ℤ) = 2 * p + k * (3 * k - 1) := by
  interval_cases n
  · exact exists_441
  · exact exists_442
  · exact exists_443
  · exact exists_444
  · exact exists_445
  · exact exists_446
  · exact exists_447
  · exact exists_448
  · exact exists_449
  · exact exists_450

private theorem exists_of_range (n : ℕ) (hn : 300 < n) (hN : n ≤ 450) :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (n : ℤ) = 2 * p + k * (3 * k - 1) := by
  have hlo : 301 ≤ n := Nat.succ_le_of_lt hn
  have hhi : n ≤ 450 := hN
  rcases Nat.lt_or_ge n 321 with hcut321 | hcut321
  · exact exists_block_301_320 n hlo (Nat.lt_succ_iff.mp hcut321)
  rcases Nat.lt_or_ge n 341 with hcut341 | hcut341
  · exact exists_block_321_340 n hcut321 (Nat.lt_succ_iff.mp hcut341)
  rcases Nat.lt_or_ge n 361 with hcut361 | hcut361
  · exact exists_block_341_360 n hcut341 (Nat.lt_succ_iff.mp hcut361)
  rcases Nat.lt_or_ge n 381 with hcut381 | hcut381
  · exact exists_block_361_380 n hcut361 (Nat.lt_succ_iff.mp hcut381)
  rcases Nat.lt_or_ge n 401 with hcut401 | hcut401
  · exact exists_block_381_400 n hcut381 (Nat.lt_succ_iff.mp hcut401)
  rcases Nat.lt_or_ge n 421 with hcut421 | hcut421
  · exact exists_block_401_420 n hcut401 (Nat.lt_succ_iff.mp hcut421)
  rcases Nat.lt_or_ge n 441 with hcut441 | hcut441
  · exact exists_block_421_440 n hcut421 (Nat.lt_succ_iff.mp hcut441)
  exact exists_block_441_450 n hcut441 hhi

def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 450 →
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (n : ℤ) = 2 * p + k * (3 * k - 1)

def H2 : Prop :=
  ∀ n : ℕ, 450 < n →
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧
      ∃ k : ℤ, 2 * (n : ℤ) = 2 * p + k * (3 * k - 1)

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a256119_R1.H2 := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 450 n with h | h
  · exact h2 n h
  · exact h1 n hn h

end OMA.R_oeis_a256119_R1_H2_R1
