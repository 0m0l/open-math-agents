import OMAReductions.R_oeis_a282192_R1
import Mathlib

/-
  Every n with 301 ≤ n ≤ 450 is a prime plus a squarefree semiprime.
  The leftover is every n > 450.
-/

namespace OMA.R_oeis_a282192_R1_H2_R1

open OMA.S_oeis_a282192

private lemma sfs_of_primes {a b : ℕ} (ha : a.Prime) (hb : b.Prime) (hne : a ≠ b) :
    IsSquarefreeSemiprime (a * b) := by
  refine ⟨?_, ?_⟩
  · rw [Nat.squarefree_mul_iff]
    exact ⟨(Nat.coprime_primes ha hb).mpr hne, ha.squarefree, hb.squarefree⟩
  · have hperm := Nat.perm_primeFactorsList_mul ha.ne_zero hb.ne_zero
    rw [hperm.length_eq, List.length_append, Nat.primeFactorsList_prime ha, Nat.primeFactorsList_prime hb]
    rfl

private theorem exists_301 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 301 = p + m :=
  ⟨263, 2 * 19, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_302 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 302 = p + m :=
  ⟨281, 3 * 7, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_303 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 303 = p + m :=
  ⟨293, 2 * 5, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_304 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 304 = p + m :=
  ⟨283, 3 * 7, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_305 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 305 = p + m :=
  ⟨283, 2 * 11, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_306 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 306 = p + m :=
  ⟨271, 5 * 7, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_307 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 307 = p + m :=
  ⟨293, 2 * 7, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_308 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 308 = p + m :=
  ⟨293, 3 * 5, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_309 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 309 = p + m :=
  ⟨283, 2 * 13, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_310 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 310 = p + m :=
  ⟨277, 3 * 11, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_311 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 311 = p + m :=
  ⟨277, 2 * 17, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_312 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 312 = p + m :=
  ⟨277, 5 * 7, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_313 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 313 = p + m :=
  ⟨307, 2 * 3, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_314 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 314 = p + m :=
  ⟨293, 3 * 7, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_315 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 315 = p + m :=
  ⟨293, 2 * 11, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_316 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 316 = p + m :=
  ⟨283, 3 * 11, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_317 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 317 = p + m :=
  ⟨311, 2 * 3, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_318 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 318 = p + m :=
  ⟨283, 5 * 7, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_319 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 319 = p + m :=
  ⟨313, 2 * 3, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_320 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 320 = p + m :=
  ⟨281, 3 * 13, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_321 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 321 = p + m :=
  ⟨311, 2 * 5, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_322 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 322 = p + m :=
  ⟨307, 3 * 5, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_323 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 323 = p + m :=
  ⟨317, 2 * 3, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_324 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 324 = p + m :=
  ⟨269, 5 * 11, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_325 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 325 = p + m :=
  ⟨311, 2 * 7, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_326 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 326 = p + m :=
  ⟨311, 3 * 5, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_327 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 327 = p + m :=
  ⟨317, 2 * 5, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_328 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 328 = p + m :=
  ⟨313, 3 * 5, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_329 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 329 = p + m :=
  ⟨307, 2 * 11, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_330 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 330 = p + m :=
  ⟨239, 7 * 13, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_331 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 331 = p + m :=
  ⟨317, 2 * 7, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_332 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 332 = p + m :=
  ⟨317, 3 * 5, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_333 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 333 = p + m :=
  ⟨311, 2 * 11, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_334 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 334 = p + m :=
  ⟨313, 3 * 7, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_335 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 335 = p + m :=
  ⟨313, 2 * 11, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_336 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 336 = p + m :=
  ⟨281, 5 * 11, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_337 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 337 = p + m :=
  ⟨331, 2 * 3, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_338 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 338 = p + m :=
  ⟨317, 3 * 7, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_339 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 339 = p + m :=
  ⟨317, 2 * 11, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_340 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 340 = p + m :=
  ⟨307, 3 * 11, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_341 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 341 = p + m :=
  ⟨331, 2 * 5, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_342 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 342 = p + m :=
  ⟨307, 5 * 7, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_343 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 343 = p + m :=
  ⟨337, 2 * 3, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_344 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 344 = p + m :=
  ⟨311, 3 * 11, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_345 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 345 = p + m :=
  ⟨331, 2 * 7, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_346 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 346 = p + m :=
  ⟨331, 3 * 5, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_347 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 347 = p + m :=
  ⟨337, 2 * 5, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_348 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 348 = p + m :=
  ⟨313, 5 * 7, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_349 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 349 = p + m :=
  ⟨311, 2 * 19, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_350 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 350 = p + m :=
  ⟨317, 3 * 11, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_351 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 351 = p + m :=
  ⟨337, 2 * 7, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_352 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 352 = p + m :=
  ⟨337, 3 * 5, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_353 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 353 = p + m :=
  ⟨347, 2 * 3, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_354 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 354 = p + m :=
  ⟨277, 7 * 11, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_355 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 355 = p + m :=
  ⟨349, 2 * 3, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_356 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 356 = p + m :=
  ⟨317, 3 * 13, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_357 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 357 = p + m :=
  ⟨347, 2 * 5, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_358 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 358 = p + m :=
  ⟨337, 3 * 7, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_359 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 359 = p + m :=
  ⟨353, 2 * 3, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_360 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 360 = p + m :=
  ⟨283, 7 * 11, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_361 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 361 = p + m :=
  ⟨347, 2 * 7, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_362 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 362 = p + m :=
  ⟨347, 3 * 5, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_363 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 363 = p + m :=
  ⟨353, 2 * 5, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_364 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 364 = p + m :=
  ⟨349, 3 * 5, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_365 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 365 = p + m :=
  ⟨359, 2 * 3, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_366 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 366 = p + m :=
  ⟨331, 5 * 7, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_367 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 367 = p + m :=
  ⟨353, 2 * 7, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_368 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 368 = p + m :=
  ⟨353, 3 * 5, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_369 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 369 = p + m :=
  ⟨359, 2 * 5, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_370 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 370 = p + m :=
  ⟨349, 3 * 7, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_371 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 371 = p + m :=
  ⟨349, 2 * 11, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_372 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 372 = p + m :=
  ⟨337, 5 * 7, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_373 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 373 = p + m :=
  ⟨367, 2 * 3, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_374 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 374 = p + m :=
  ⟨359, 3 * 5, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_375 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 375 = p + m :=
  ⟨353, 2 * 11, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_376 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 376 = p + m :=
  ⟨337, 3 * 13, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_377 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 377 = p + m :=
  ⟨367, 2 * 5, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_378 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 378 = p + m :=
  ⟨313, 5 * 13, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_379 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 379 = p + m :=
  ⟨373, 2 * 3, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_380 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 380 = p + m :=
  ⟨359, 3 * 7, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_381 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 381 = p + m :=
  ⟨367, 2 * 7, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_382 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 382 = p + m :=
  ⟨367, 3 * 5, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_383 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 383 = p + m :=
  ⟨373, 2 * 5, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_384 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 384 = p + m :=
  ⟨349, 5 * 7, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_385 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 385 = p + m :=
  ⟨379, 2 * 3, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_386 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 386 = p + m :=
  ⟨353, 3 * 11, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_387 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 387 = p + m :=
  ⟨373, 2 * 7, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_388 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 388 = p + m :=
  ⟨373, 3 * 5, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_389 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 389 = p + m :=
  ⟨383, 2 * 3, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_390 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 390 = p + m :=
  ⟨313, 7 * 11, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_391 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 391 = p + m :=
  ⟨353, 2 * 19, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_392 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 392 = p + m :=
  ⟨359, 3 * 11, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_393 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 393 = p + m :=
  ⟨383, 2 * 5, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_394 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 394 = p + m :=
  ⟨379, 3 * 5, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_395 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 395 = p + m :=
  ⟨389, 2 * 3, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_396 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 396 = p + m :=
  ⟨331, 5 * 13, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_397 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 397 = p + m :=
  ⟨383, 2 * 7, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_398 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 398 = p + m :=
  ⟨383, 3 * 5, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_399 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 399 = p + m :=
  ⟨389, 2 * 5, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_400 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 400 = p + m :=
  ⟨379, 3 * 7, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_401 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 401 = p + m :=
  ⟨379, 2 * 11, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_402 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 402 = p + m :=
  ⟨367, 5 * 7, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_403 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 403 = p + m :=
  ⟨397, 2 * 3, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_404 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 404 = p + m :=
  ⟨389, 3 * 5, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_405 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 405 = p + m :=
  ⟨383, 2 * 11, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_406 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 406 = p + m :=
  ⟨373, 3 * 11, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_407 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 407 = p + m :=
  ⟨401, 2 * 3, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_408 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 408 = p + m :=
  ⟨373, 5 * 7, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_409 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 409 = p + m :=
  ⟨383, 2 * 13, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_410 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 410 = p + m :=
  ⟨389, 3 * 7, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_411 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 411 = p + m :=
  ⟨401, 2 * 5, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_412 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 412 = p + m :=
  ⟨397, 3 * 5, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_413 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 413 = p + m :=
  ⟨379, 2 * 17, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_414 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 414 = p + m :=
  ⟨379, 5 * 7, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_415 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 415 = p + m :=
  ⟨409, 2 * 3, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_416 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 416 = p + m :=
  ⟨401, 3 * 5, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_417 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 417 = p + m :=
  ⟨383, 2 * 17, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_418 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 418 = p + m :=
  ⟨397, 3 * 7, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_419 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 419 = p + m :=
  ⟨409, 2 * 5, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_420 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 420 = p + m :=
  ⟨277, 11 * 13, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_421 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 421 = p + m :=
  ⟨383, 2 * 19, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_422 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 422 = p + m :=
  ⟨401, 3 * 7, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_423 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 423 = p + m :=
  ⟨409, 2 * 7, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_424 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 424 = p + m :=
  ⟨409, 3 * 5, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_425 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 425 = p + m :=
  ⟨419, 2 * 3, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_426 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 426 = p + m :=
  ⟨349, 7 * 11, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_427 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 427 = p + m :=
  ⟨421, 2 * 3, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_428 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 428 = p + m :=
  ⟨389, 3 * 13, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_429 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 429 = p + m :=
  ⟨419, 2 * 5, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_430 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 430 = p + m :=
  ⟨409, 3 * 7, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_431 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 431 = p + m :=
  ⟨421, 2 * 5, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_432 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 432 = p + m :=
  ⟨397, 5 * 7, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_433 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 433 = p + m :=
  ⟨419, 2 * 7, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_434 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 434 = p + m :=
  ⟨419, 3 * 5, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_435 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 435 = p + m :=
  ⟨421, 2 * 7, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_436 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 436 = p + m :=
  ⟨421, 3 * 5, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_437 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 437 = p + m :=
  ⟨431, 2 * 3, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_438 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 438 = p + m :=
  ⟨383, 5 * 11, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_439 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 439 = p + m :=
  ⟨433, 2 * 3, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_440 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 440 = p + m :=
  ⟨419, 3 * 7, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_441 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 441 = p + m :=
  ⟨431, 2 * 5, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_442 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 442 = p + m :=
  ⟨421, 3 * 7, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_443 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 443 = p + m :=
  ⟨433, 2 * 5, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_444 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 444 = p + m :=
  ⟨409, 5 * 7, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_445 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 445 = p + m :=
  ⟨439, 2 * 3, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_446 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 446 = p + m :=
  ⟨431, 3 * 5, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_447 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 447 = p + m :=
  ⟨433, 2 * 7, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_448 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 448 = p + m :=
  ⟨433, 3 * 5, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_449 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 449 = p + m :=
  ⟨443, 2 * 3, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_450 : ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ 450 = p + m :=
  ⟨373, 7 * 11, by norm_num, sfs_of_primes (by norm_num) (by norm_num) (by norm_num), by norm_num⟩
private theorem exists_block_301_320 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 320) :
    ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ n = p + m := by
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
    ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ n = p + m := by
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
    ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ n = p + m := by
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
    ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ n = p + m := by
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
    ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ n = p + m := by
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
    ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ n = p + m := by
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
    ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ n = p + m := by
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
    ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ n = p + m := by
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
    ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ n = p + m := by
  rcases Nat.lt_or_ge n 321 with h321 | h321
  · exact exists_block_301_320 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h321)
  rcases Nat.lt_or_ge n 341 with h341 | h341
  · exact exists_block_321_340 n h321 (Nat.lt_succ_iff.mp h341)
  rcases Nat.lt_or_ge n 361 with h361 | h361
  · exact exists_block_341_360 n h341 (Nat.lt_succ_iff.mp h361)
  rcases Nat.lt_or_ge n 381 with h381 | h381
  · exact exists_block_361_380 n h361 (Nat.lt_succ_iff.mp h381)
  rcases Nat.lt_or_ge n 401 with h401 | h401
  · exact exists_block_381_400 n h381 (Nat.lt_succ_iff.mp h401)
  rcases Nat.lt_or_ge n 421 with h421 | h421
  · exact exists_block_401_420 n h401 (Nat.lt_succ_iff.mp h421)
  rcases Nat.lt_or_ge n 441 with h441 | h441
  · exact exists_block_421_440 n h421 (Nat.lt_succ_iff.mp h441)
  exact exists_block_441_450 n h441 hN

def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 450 → (30 < n → ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ n = p + m)

def H2 : Prop :=
  ∀ n : ℕ, 450 < n → (30 < n → ∃ p m : ℕ, p.Prime ∧ IsSquarefreeSemiprime m ∧ n = p + m)

theorem H1_holds : H1 := by
  intro n hn hN _
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a282192_R1.H2 := by
  intro h1 h2 n hn h30
  rcases Nat.lt_or_ge 450 n with h | h
  · exact h2 n h h30
  · exact h1 n hn h h30

end OMA.R_oeis_a282192_R1_H2_R1
