import OMAReductions.R_oeis_a316141_R1
import Mathlib

/-
  Every n with 300 < n ≤ 450 is an explicit sum of an odd prime and a product
  of a Fibonacci number and a Lucas number. The leftover is the same claim
  for every n > 450.
-/

namespace OMA.R_oeis_a316141_R1_H2_R1

open OMA.S_oeis_a316141

private theorem prime_53 : Nat.Prime 53 := by norm_num
private theorem prime_59 : Nat.Prime 59 := by norm_num
private theorem prime_73 : Nat.Prime 73 := by norm_num
private theorem prime_89 : Nat.Prime 89 := by norm_num
private theorem prime_109 : Nat.Prime 109 := by norm_num
private theorem prime_127 : Nat.Prime 127 := by norm_num
private theorem prime_173 : Nat.Prime 173 := by norm_num
private theorem prime_179 : Nat.Prime 179 := by norm_num
private theorem prime_227 : Nat.Prime 227 := by norm_num
private theorem prime_229 : Nat.Prime 229 := by norm_num
private theorem prime_233 : Nat.Prime 233 := by norm_num
private theorem prime_251 : Nat.Prime 251 := by norm_num
private theorem prime_257 : Nat.Prime 257 := by norm_num
private theorem prime_263 : Nat.Prime 263 := by norm_num
private theorem prime_269 : Nat.Prime 269 := by norm_num
private theorem prime_271 : Nat.Prime 271 := by norm_num
private theorem prime_277 : Nat.Prime 277 := by norm_num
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
private theorem prime_443 : Nat.Prime 443 := by norm_num
private theorem prime_449 : Nat.Prime 449 := by norm_num

private theorem exists_301 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 301 :=
  ⟨283, 1, 6, prime_283, by decide, by decide, by decide, by decide⟩
private theorem exists_302 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 302 :=
  ⟨179, 1, 10, prime_179, by decide, by decide, by decide, by decide⟩
private theorem exists_303 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 303 :=
  ⟨227, 1, 9, prime_227, by decide, by decide, by decide, by decide⟩
private theorem exists_304 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 304 :=
  ⟨293, 1, 5, prime_293, by decide, by decide, by decide, by decide⟩
private theorem exists_305 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 305 :=
  ⟨229, 1, 9, prime_229, by decide, by decide, by decide, by decide⟩
private theorem exists_306 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 306 :=
  ⟨277, 1, 7, prime_277, by decide, by decide, by decide, by decide⟩
private theorem exists_307 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 307 :=
  ⟨293, 3, 4, prime_293, by decide, by decide, by decide, by decide⟩
private theorem exists_308 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 308 :=
  ⟨307, 1, 1, prime_307, by decide, by decide, by decide, by decide⟩
private theorem exists_309 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 309 :=
  ⟨233, 1, 9, prime_233, by decide, by decide, by decide, by decide⟩
private theorem exists_310 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 310 :=
  ⟨307, 1, 2, prime_307, by decide, by decide, by decide, by decide⟩
private theorem exists_311 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 311 :=
  ⟨307, 1, 3, prime_307, by decide, by decide, by decide, by decide⟩
private theorem exists_312 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 312 :=
  ⟨311, 1, 1, prime_311, by decide, by decide, by decide, by decide⟩
private theorem exists_313 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 313 :=
  ⟨311, 3, 1, prime_311, by decide, by decide, by decide, by decide⟩
private theorem exists_314 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 314 :=
  ⟨313, 1, 1, prime_313, by decide, by decide, by decide, by decide⟩
private theorem exists_315 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 315 :=
  ⟨311, 1, 3, prime_311, by decide, by decide, by decide, by decide⟩
private theorem exists_316 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 316 :=
  ⟨313, 1, 2, prime_313, by decide, by decide, by decide, by decide⟩
private theorem exists_317 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 317 :=
  ⟨313, 1, 3, prime_313, by decide, by decide, by decide, by decide⟩
private theorem exists_318 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 318 :=
  ⟨317, 1, 1, prime_317, by decide, by decide, by decide, by decide⟩
private theorem exists_319 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 319 :=
  ⟨317, 3, 1, prime_317, by decide, by decide, by decide, by decide⟩
private theorem exists_320 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 320 :=
  ⟨317, 1, 2, prime_317, by decide, by decide, by decide, by decide⟩
private theorem exists_321 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 321 :=
  ⟨317, 1, 3, prime_317, by decide, by decide, by decide, by decide⟩
private theorem exists_322 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 322 :=
  ⟨311, 1, 5, prime_311, by decide, by decide, by decide, by decide⟩
private theorem exists_323 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 323 :=
  ⟨317, 3, 2, prime_317, by decide, by decide, by decide, by decide⟩
private theorem exists_324 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 324 :=
  ⟨317, 1, 4, prime_317, by decide, by decide, by decide, by decide⟩
private theorem exists_325 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 325 :=
  ⟨307, 1, 6, prime_307, by decide, by decide, by decide, by decide⟩
private theorem exists_326 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 326 :=
  ⟨127, 1, 11, prime_127, by decide, by decide, by decide, by decide⟩
private theorem exists_327 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 327 :=
  ⟨251, 1, 9, prime_251, by decide, by decide, by decide, by decide⟩
private theorem exists_328 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 328 :=
  ⟨317, 1, 5, prime_317, by decide, by decide, by decide, by decide⟩
private theorem exists_329 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 329 :=
  ⟨311, 1, 6, prime_311, by decide, by decide, by decide, by decide⟩
private theorem exists_330 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 330 :=
  ⟨283, 1, 8, prime_283, by decide, by decide, by decide, by decide⟩
private theorem exists_331 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 331 :=
  ⟨313, 1, 6, prime_313, by decide, by decide, by decide, by decide⟩
private theorem exists_332 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 332 :=
  ⟨331, 1, 1, prime_331, by decide, by decide, by decide, by decide⟩
private theorem exists_333 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 333 :=
  ⟨257, 1, 9, prime_257, by decide, by decide, by decide, by decide⟩
private theorem exists_334 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 334 :=
  ⟨331, 1, 2, prime_331, by decide, by decide, by decide, by decide⟩
private theorem exists_335 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 335 :=
  ⟨331, 1, 3, prime_331, by decide, by decide, by decide, by decide⟩
private theorem exists_336 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 336 :=
  ⟨307, 1, 7, prime_307, by decide, by decide, by decide, by decide⟩
private theorem exists_337 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 337 :=
  ⟨331, 3, 2, prime_331, by decide, by decide, by decide, by decide⟩
private theorem exists_338 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 338 :=
  ⟨337, 1, 1, prime_337, by decide, by decide, by decide, by decide⟩
private theorem exists_339 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 339 :=
  ⟨263, 1, 9, prime_263, by decide, by decide, by decide, by decide⟩
private theorem exists_340 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 340 :=
  ⟨337, 1, 2, prime_337, by decide, by decide, by decide, by decide⟩
private theorem exists_341 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 341 :=
  ⟨337, 1, 3, prime_337, by decide, by decide, by decide, by decide⟩
private theorem exists_342 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 342 :=
  ⟨331, 1, 5, prime_331, by decide, by decide, by decide, by decide⟩
private theorem exists_343 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 343 :=
  ⟨337, 3, 2, prime_337, by decide, by decide, by decide, by decide⟩
private theorem exists_344 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 344 :=
  ⟨337, 1, 4, prime_337, by decide, by decide, by decide, by decide⟩
private theorem exists_345 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 345 :=
  ⟨269, 1, 9, prime_269, by decide, by decide, by decide, by decide⟩
private theorem exists_346 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 346 :=
  ⟨317, 1, 7, prime_317, by decide, by decide, by decide, by decide⟩
private theorem exists_347 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 347 :=
  ⟨271, 1, 9, prime_271, by decide, by decide, by decide, by decide⟩
private theorem exists_348 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 348 :=
  ⟨347, 1, 1, prime_347, by decide, by decide, by decide, by decide⟩
private theorem exists_349 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 349 :=
  ⟨331, 1, 6, prime_331, by decide, by decide, by decide, by decide⟩
private theorem exists_350 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 350 :=
  ⟨349, 1, 1, prime_349, by decide, by decide, by decide, by decide⟩
private theorem exists_351 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 351 :=
  ⟨347, 1, 3, prime_347, by decide, by decide, by decide, by decide⟩
private theorem exists_352 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 352 :=
  ⟨349, 1, 2, prime_349, by decide, by decide, by decide, by decide⟩
private theorem exists_353 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 353 :=
  ⟨349, 1, 3, prime_349, by decide, by decide, by decide, by decide⟩
private theorem exists_354 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 354 :=
  ⟨353, 1, 1, prime_353, by decide, by decide, by decide, by decide⟩
private theorem exists_355 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 355 :=
  ⟨337, 1, 6, prime_337, by decide, by decide, by decide, by decide⟩
private theorem exists_356 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 356 :=
  ⟨353, 1, 2, prime_353, by decide, by decide, by decide, by decide⟩
private theorem exists_357 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 357 :=
  ⟨353, 1, 3, prime_353, by decide, by decide, by decide, by decide⟩
private theorem exists_358 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 358 :=
  ⟨347, 1, 5, prime_347, by decide, by decide, by decide, by decide⟩
private theorem exists_359 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 359 :=
  ⟨283, 1, 9, prime_283, by decide, by decide, by decide, by decide⟩
private theorem exists_360 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 360 :=
  ⟨359, 1, 1, prime_359, by decide, by decide, by decide, by decide⟩
private theorem exists_361 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 361 :=
  ⟨359, 3, 1, prime_359, by decide, by decide, by decide, by decide⟩
private theorem exists_362 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 362 :=
  ⟨359, 1, 2, prime_359, by decide, by decide, by decide, by decide⟩
private theorem exists_363 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 363 :=
  ⟨359, 1, 3, prime_359, by decide, by decide, by decide, by decide⟩
private theorem exists_364 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 364 :=
  ⟨353, 1, 5, prime_353, by decide, by decide, by decide, by decide⟩
private theorem exists_365 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 365 :=
  ⟨347, 1, 6, prime_347, by decide, by decide, by decide, by decide⟩
private theorem exists_366 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 366 :=
  ⟨359, 1, 4, prime_359, by decide, by decide, by decide, by decide⟩
private theorem exists_367 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 367 :=
  ⟨349, 1, 6, prime_349, by decide, by decide, by decide, by decide⟩
private theorem exists_368 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 368 :=
  ⟨367, 1, 1, prime_367, by decide, by decide, by decide, by decide⟩
private theorem exists_369 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 369 :=
  ⟨293, 1, 9, prime_293, by decide, by decide, by decide, by decide⟩
private theorem exists_370 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 370 :=
  ⟨367, 1, 2, prime_367, by decide, by decide, by decide, by decide⟩
private theorem exists_371 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 371 :=
  ⟨367, 1, 3, prime_367, by decide, by decide, by decide, by decide⟩
private theorem exists_372 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 372 :=
  ⟨173, 1, 11, prime_173, by decide, by decide, by decide, by decide⟩
private theorem exists_373 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 373 :=
  ⟨367, 3, 2, prime_367, by decide, by decide, by decide, by decide⟩
private theorem exists_374 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 374 :=
  ⟨373, 1, 1, prime_373, by decide, by decide, by decide, by decide⟩
private theorem exists_375 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 375 :=
  ⟨53, 1, 12, prime_53, by decide, by decide, by decide, by decide⟩
private theorem exists_376 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 376 :=
  ⟨373, 1, 2, prime_373, by decide, by decide, by decide, by decide⟩
private theorem exists_377 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 377 :=
  ⟨373, 1, 3, prime_373, by decide, by decide, by decide, by decide⟩
private theorem exists_378 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 378 :=
  ⟨367, 1, 5, prime_367, by decide, by decide, by decide, by decide⟩
private theorem exists_379 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 379 :=
  ⟨373, 3, 2, prime_373, by decide, by decide, by decide, by decide⟩
private theorem exists_380 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 380 :=
  ⟨379, 1, 1, prime_379, by decide, by decide, by decide, by decide⟩
private theorem exists_381 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 381 :=
  ⟨59, 1, 12, prime_59, by decide, by decide, by decide, by decide⟩
private theorem exists_382 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 382 :=
  ⟨379, 1, 2, prime_379, by decide, by decide, by decide, by decide⟩
private theorem exists_383 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 383 :=
  ⟨379, 1, 3, prime_379, by decide, by decide, by decide, by decide⟩
private theorem exists_384 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 384 :=
  ⟨383, 1, 1, prime_383, by decide, by decide, by decide, by decide⟩
private theorem exists_385 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 385 :=
  ⟨367, 1, 6, prime_367, by decide, by decide, by decide, by decide⟩
private theorem exists_386 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 386 :=
  ⟨383, 1, 2, prime_383, by decide, by decide, by decide, by decide⟩
private theorem exists_387 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 387 :=
  ⟨383, 1, 3, prime_383, by decide, by decide, by decide, by decide⟩
private theorem exists_388 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 388 :=
  ⟨359, 1, 7, prime_359, by decide, by decide, by decide, by decide⟩
private theorem exists_389 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 389 :=
  ⟨313, 1, 9, prime_313, by decide, by decide, by decide, by decide⟩
private theorem exists_390 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 390 :=
  ⟨389, 1, 1, prime_389, by decide, by decide, by decide, by decide⟩
private theorem exists_391 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 391 :=
  ⟨373, 1, 6, prime_373, by decide, by decide, by decide, by decide⟩
private theorem exists_392 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 392 :=
  ⟨389, 1, 2, prime_389, by decide, by decide, by decide, by decide⟩
private theorem exists_393 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 393 :=
  ⟨389, 1, 3, prime_389, by decide, by decide, by decide, by decide⟩
private theorem exists_394 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 394 :=
  ⟨383, 1, 5, prime_383, by decide, by decide, by decide, by decide⟩
private theorem exists_395 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 395 :=
  ⟨73, 1, 12, prime_73, by decide, by decide, by decide, by decide⟩
private theorem exists_396 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 396 :=
  ⟨389, 1, 4, prime_389, by decide, by decide, by decide, by decide⟩
private theorem exists_397 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 397 :=
  ⟨379, 1, 6, prime_379, by decide, by decide, by decide, by decide⟩
private theorem exists_398 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 398 :=
  ⟨397, 1, 1, prime_397, by decide, by decide, by decide, by decide⟩
private theorem exists_399 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 399 :=
  ⟨397, 3, 1, prime_397, by decide, by decide, by decide, by decide⟩
private theorem exists_400 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 400 :=
  ⟨397, 1, 2, prime_397, by decide, by decide, by decide, by decide⟩
private theorem exists_401 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 401 :=
  ⟨397, 1, 3, prime_397, by decide, by decide, by decide, by decide⟩
private theorem exists_402 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 402 :=
  ⟨401, 1, 1, prime_401, by decide, by decide, by decide, by decide⟩
private theorem exists_403 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 403 :=
  ⟨401, 3, 1, prime_401, by decide, by decide, by decide, by decide⟩
private theorem exists_404 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 404 :=
  ⟨401, 1, 2, prime_401, by decide, by decide, by decide, by decide⟩
private theorem exists_405 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 405 :=
  ⟨401, 1, 3, prime_401, by decide, by decide, by decide, by decide⟩
private theorem exists_406 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 406 :=
  ⟨359, 1, 8, prime_359, by decide, by decide, by decide, by decide⟩
private theorem exists_407 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 407 :=
  ⟨389, 1, 6, prime_389, by decide, by decide, by decide, by decide⟩
private theorem exists_408 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 408 :=
  ⟨401, 1, 4, prime_401, by decide, by decide, by decide, by decide⟩
private theorem exists_409 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 409 :=
  ⟨401, 3, 3, prime_401, by decide, by decide, by decide, by decide⟩
private theorem exists_410 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 410 :=
  ⟨409, 1, 1, prime_409, by decide, by decide, by decide, by decide⟩
private theorem exists_411 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 411 :=
  ⟨89, 1, 12, prime_89, by decide, by decide, by decide, by decide⟩
private theorem exists_412 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 412 :=
  ⟨409, 1, 2, prime_409, by decide, by decide, by decide, by decide⟩
private theorem exists_413 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 413 :=
  ⟨409, 1, 3, prime_409, by decide, by decide, by decide, by decide⟩
private theorem exists_414 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 414 :=
  ⟨367, 1, 8, prime_367, by decide, by decide, by decide, by decide⟩
private theorem exists_415 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 415 :=
  ⟨397, 1, 6, prime_397, by decide, by decide, by decide, by decide⟩
private theorem exists_416 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 416 :=
  ⟨409, 1, 4, prime_409, by decide, by decide, by decide, by decide⟩
private theorem exists_417 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 417 :=
  ⟨409, 3, 3, prime_409, by decide, by decide, by decide, by decide⟩
private theorem exists_418 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 418 :=
  ⟨389, 1, 7, prime_389, by decide, by decide, by decide, by decide⟩
private theorem exists_419 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 419 :=
  ⟨401, 1, 6, prime_401, by decide, by decide, by decide, by decide⟩
private theorem exists_420 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 420 :=
  ⟨419, 1, 1, prime_419, by decide, by decide, by decide, by decide⟩
private theorem exists_421 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 421 :=
  ⟨419, 3, 1, prime_419, by decide, by decide, by decide, by decide⟩
private theorem exists_422 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 422 :=
  ⟨421, 1, 1, prime_421, by decide, by decide, by decide, by decide⟩
private theorem exists_423 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 423 :=
  ⟨419, 1, 3, prime_419, by decide, by decide, by decide, by decide⟩
private theorem exists_424 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 424 :=
  ⟨421, 1, 2, prime_421, by decide, by decide, by decide, by decide⟩
private theorem exists_425 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 425 :=
  ⟨421, 1, 3, prime_421, by decide, by decide, by decide, by decide⟩
private theorem exists_426 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 426 :=
  ⟨419, 1, 4, prime_419, by decide, by decide, by decide, by decide⟩
private theorem exists_427 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 427 :=
  ⟨409, 1, 6, prime_409, by decide, by decide, by decide, by decide⟩
private theorem exists_428 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 428 :=
  ⟨421, 1, 4, prime_421, by decide, by decide, by decide, by decide⟩
private theorem exists_429 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 429 :=
  ⟨353, 1, 9, prime_353, by decide, by decide, by decide, by decide⟩
private theorem exists_430 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 430 :=
  ⟨419, 1, 5, prime_419, by decide, by decide, by decide, by decide⟩
private theorem exists_431 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 431 :=
  ⟨109, 1, 12, prime_109, by decide, by decide, by decide, by decide⟩
private theorem exists_432 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 432 :=
  ⟨431, 1, 1, prime_431, by decide, by decide, by decide, by decide⟩
private theorem exists_433 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 433 :=
  ⟨431, 3, 1, prime_431, by decide, by decide, by decide, by decide⟩
private theorem exists_434 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 434 :=
  ⟨433, 1, 1, prime_433, by decide, by decide, by decide, by decide⟩
private theorem exists_435 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 435 :=
  ⟨431, 1, 3, prime_431, by decide, by decide, by decide, by decide⟩
private theorem exists_436 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 436 :=
  ⟨433, 1, 2, prime_433, by decide, by decide, by decide, by decide⟩
private theorem exists_437 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 437 :=
  ⟨433, 1, 3, prime_433, by decide, by decide, by decide, by decide⟩
private theorem exists_438 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 438 :=
  ⟨431, 1, 4, prime_431, by decide, by decide, by decide, by decide⟩
private theorem exists_439 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 439 :=
  ⟨421, 1, 6, prime_421, by decide, by decide, by decide, by decide⟩
private theorem exists_440 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 440 :=
  ⟨439, 1, 1, prime_439, by decide, by decide, by decide, by decide⟩
private theorem exists_441 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 441 :=
  ⟨439, 3, 1, prime_439, by decide, by decide, by decide, by decide⟩
private theorem exists_442 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 442 :=
  ⟨439, 1, 2, prime_439, by decide, by decide, by decide, by decide⟩
private theorem exists_443 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 443 :=
  ⟨439, 1, 3, prime_439, by decide, by decide, by decide, by decide⟩
private theorem exists_444 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 444 :=
  ⟨443, 1, 1, prime_443, by decide, by decide, by decide, by decide⟩
private theorem exists_445 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 445 :=
  ⟨443, 3, 1, prime_443, by decide, by decide, by decide, by decide⟩
private theorem exists_446 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 446 :=
  ⟨443, 1, 2, prime_443, by decide, by decide, by decide, by decide⟩
private theorem exists_447 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 447 :=
  ⟨443, 1, 3, prime_443, by decide, by decide, by decide, by decide⟩
private theorem exists_448 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 448 :=
  ⟨419, 1, 7, prime_419, by decide, by decide, by decide, by decide⟩
private theorem exists_449 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 449 :=
  ⟨431, 1, 6, prime_431, by decide, by decide, by decide, by decide⟩
private theorem exists_450 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 450 :=
  ⟨449, 1, 1, prime_449, by decide, by decide, by decide, by decide⟩

private theorem exists_block_301_320 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 320) :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = n := by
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
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = n := by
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
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = n := by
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
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = n := by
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
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = n := by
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
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = n := by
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
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = n := by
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
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = n := by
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
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = n := by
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
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = n

def H2 : Prop :=
  ∀ n : ℕ, 450 < n →
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = n

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a316141_R1.H2 := by
  intro h1 h2 n hn _hn1
  rcases Nat.lt_or_ge 450 n with h | h
  · exact h2 n h
  · exact h1 n hn h

end OMA.R_oeis_a316141_R1_H2_R1
