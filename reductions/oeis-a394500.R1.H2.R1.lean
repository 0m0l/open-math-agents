import OMAReductions.R_oeis_a394500_R1
import Mathlib

/-
  Every n with 300 < n ≤ 450 is a sum of a positive non-squarefree number and a
  prime. The leftover is the same claim for every n > 450.
-/

namespace OMA.R_oeis_a394500_R1_H2_R1

private theorem prime_199 : Nat.Prime 199 := by norm_num
private theorem prime_227 : Nat.Prime 227 := by norm_num
private theorem prime_233 : Nat.Prime 233 := by norm_num
private theorem prime_251 : Nat.Prime 251 := by norm_num
private theorem prime_263 : Nat.Prime 263 := by norm_num
private theorem prime_269 : Nat.Prime 269 := by norm_num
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
private theorem prime_443 : Nat.Prime 443 := by norm_num

private theorem not_squarefree_4 : ¬ Squarefree 4 := by
  intro h
  have : IsUnit (2 : ℕ) := h 2 (by decide)
  rw [Nat.isUnit_iff] at this
  exact (by decide : 2 ≠ 1) this

private theorem not_squarefree_8 : ¬ Squarefree 8 := by
  intro h
  have : IsUnit (2 : ℕ) := h 2 (by decide)
  rw [Nat.isUnit_iff] at this
  exact (by decide : 2 ≠ 1) this

private theorem not_squarefree_9 : ¬ Squarefree 9 := by
  intro h
  have : IsUnit (3 : ℕ) := h 3 (by decide)
  rw [Nat.isUnit_iff] at this
  exact (by decide : 3 ≠ 1) this

private theorem not_squarefree_12 : ¬ Squarefree 12 := by
  intro h
  have : IsUnit (2 : ℕ) := h 2 (by decide)
  rw [Nat.isUnit_iff] at this
  exact (by decide : 2 ≠ 1) this

private theorem not_squarefree_16 : ¬ Squarefree 16 := by
  intro h
  have : IsUnit (2 : ℕ) := h 2 (by decide)
  rw [Nat.isUnit_iff] at this
  exact (by decide : 2 ≠ 1) this

private theorem not_squarefree_18 : ¬ Squarefree 18 := by
  intro h
  have : IsUnit (3 : ℕ) := h 3 (by decide)
  rw [Nat.isUnit_iff] at this
  exact (by decide : 3 ≠ 1) this

private theorem not_squarefree_20 : ¬ Squarefree 20 := by
  intro h
  have : IsUnit (2 : ℕ) := h 2 (by decide)
  rw [Nat.isUnit_iff] at this
  exact (by decide : 2 ≠ 1) this

private theorem not_squarefree_24 : ¬ Squarefree 24 := by
  intro h
  have : IsUnit (2 : ℕ) := h 2 (by decide)
  rw [Nat.isUnit_iff] at this
  exact (by decide : 2 ≠ 1) this

private theorem not_squarefree_25 : ¬ Squarefree 25 := by
  intro h
  have : IsUnit (5 : ℕ) := h 5 (by decide)
  rw [Nat.isUnit_iff] at this
  exact (by decide : 5 ≠ 1) this

private theorem not_squarefree_27 : ¬ Squarefree 27 := by
  intro h
  have : IsUnit (3 : ℕ) := h 3 (by decide)
  rw [Nat.isUnit_iff] at this
  exact (by decide : 3 ≠ 1) this

private theorem not_squarefree_28 : ¬ Squarefree 28 := by
  intro h
  have : IsUnit (2 : ℕ) := h 2 (by decide)
  rw [Nat.isUnit_iff] at this
  exact (by decide : 2 ≠ 1) this

private theorem not_squarefree_45 : ¬ Squarefree 45 := by
  intro h
  have : IsUnit (3 : ℕ) := h 3 (by decide)
  rw [Nat.isUnit_iff] at this
  exact (by decide : 3 ≠ 1) this

private theorem not_squarefree_49 : ¬ Squarefree 49 := by
  intro h
  have : IsUnit (7 : ℕ) := h 7 (by decide)
  rw [Nat.isUnit_iff] at this
  exact (by decide : 7 ≠ 1) this

private theorem not_squarefree_63 : ¬ Squarefree 63 := by
  intro h
  have : IsUnit (3 : ℕ) := h 3 (by decide)
  rw [Nat.isUnit_iff] at this
  exact (by decide : 3 ≠ 1) this

private theorem not_squarefree_81 : ¬ Squarefree 81 := by
  intro h
  have : IsUnit (3 : ℕ) := h 3 (by decide)
  rw [Nat.isUnit_iff] at this
  exact (by decide : 3 ≠ 1) this

private theorem not_squarefree_121 : ¬ Squarefree 121 := by
  intro h
  have : IsUnit (11 : ℕ) := h 11 (by decide)
  rw [Nat.isUnit_iff] at this
  exact (by decide : 11 ≠ 1) this

private theorem not_squarefree_125 : ¬ Squarefree 125 := by
  intro h
  have : IsUnit (5 : ℕ) := h 5 (by decide)
  rw [Nat.isUnit_iff] at this
  exact (by decide : 5 ≠ 1) this

private theorem not_squarefree_169 : ¬ Squarefree 169 := by
  intro h
  have : IsUnit (13 : ℕ) := h 13 (by decide)
  rw [Nat.isUnit_iff] at this
  exact (by decide : 13 ≠ 1) this

private theorem exists_301 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 301 := by
  refine ⟨8, 293, by decide, not_squarefree_8, prime_293, by decide⟩
private theorem exists_302 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 302 := by
  refine ⟨9, 293, by decide, not_squarefree_9, prime_293, by decide⟩
private theorem exists_303 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 303 := by
  refine ⟨20, 283, by decide, not_squarefree_20, prime_283, by decide⟩
private theorem exists_304 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 304 := by
  refine ⟨27, 277, by decide, not_squarefree_27, prime_277, by decide⟩
private theorem exists_305 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 305 := by
  refine ⟨12, 293, by decide, not_squarefree_12, prime_293, by decide⟩
private theorem exists_306 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 306 := by
  refine ⟨25, 281, by decide, not_squarefree_25, prime_281, by decide⟩
private theorem exists_307 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 307 := by
  refine ⟨24, 283, by decide, not_squarefree_24, prime_283, by decide⟩
private theorem exists_308 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 308 := by
  refine ⟨25, 283, by decide, not_squarefree_25, prime_283, by decide⟩
private theorem exists_309 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 309 := by
  refine ⟨16, 293, by decide, not_squarefree_16, prime_293, by decide⟩
private theorem exists_310 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 310 := by
  refine ⟨27, 283, by decide, not_squarefree_27, prime_283, by decide⟩
private theorem exists_311 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 311 := by
  refine ⟨4, 307, by decide, not_squarefree_4, prime_307, by decide⟩
private theorem exists_312 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 312 := by
  refine ⟨49, 263, by decide, not_squarefree_49, prime_263, by decide⟩
private theorem exists_313 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 313 := by
  refine ⟨20, 293, by decide, not_squarefree_20, prime_293, by decide⟩
private theorem exists_314 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 314 := by
  refine ⟨45, 269, by decide, not_squarefree_45, prime_269, by decide⟩
private theorem exists_315 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 315 := by
  refine ⟨4, 311, by decide, not_squarefree_4, prime_311, by decide⟩
private theorem exists_316 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 316 := by
  refine ⟨9, 307, by decide, not_squarefree_9, prime_307, by decide⟩
private theorem exists_317 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 317 := by
  refine ⟨4, 313, by decide, not_squarefree_4, prime_313, by decide⟩
private theorem exists_318 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 318 := by
  refine ⟨25, 293, by decide, not_squarefree_25, prime_293, by decide⟩
private theorem exists_319 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 319 := by
  refine ⟨8, 311, by decide, not_squarefree_8, prime_311, by decide⟩
private theorem exists_320 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 320 := by
  refine ⟨9, 311, by decide, not_squarefree_9, prime_311, by decide⟩
private theorem exists_321 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 321 := by
  refine ⟨4, 317, by decide, not_squarefree_4, prime_317, by decide⟩
private theorem exists_322 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 322 := by
  refine ⟨9, 313, by decide, not_squarefree_9, prime_313, by decide⟩
private theorem exists_323 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 323 := by
  refine ⟨12, 311, by decide, not_squarefree_12, prime_311, by decide⟩
private theorem exists_324 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 324 := by
  refine ⟨125, 199, by decide, not_squarefree_125, prime_199, by decide⟩
private theorem exists_325 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 325 := by
  refine ⟨8, 317, by decide, not_squarefree_8, prime_317, by decide⟩
private theorem exists_326 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 326 := by
  refine ⟨9, 317, by decide, not_squarefree_9, prime_317, by decide⟩
private theorem exists_327 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 327 := by
  refine ⟨16, 311, by decide, not_squarefree_16, prime_311, by decide⟩
private theorem exists_328 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 328 := by
  refine ⟨45, 283, by decide, not_squarefree_45, prime_283, by decide⟩
private theorem exists_329 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 329 := by
  refine ⟨12, 317, by decide, not_squarefree_12, prime_317, by decide⟩
private theorem exists_330 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 330 := by
  refine ⟨49, 281, by decide, not_squarefree_49, prime_281, by decide⟩
private theorem exists_331 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 331 := by
  refine ⟨18, 313, by decide, not_squarefree_18, prime_313, by decide⟩
private theorem exists_332 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 332 := by
  refine ⟨25, 307, by decide, not_squarefree_25, prime_307, by decide⟩
private theorem exists_333 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 333 := by
  refine ⟨16, 317, by decide, not_squarefree_16, prime_317, by decide⟩
private theorem exists_334 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 334 := by
  refine ⟨27, 307, by decide, not_squarefree_27, prime_307, by decide⟩
private theorem exists_335 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 335 := by
  refine ⟨4, 331, by decide, not_squarefree_4, prime_331, by decide⟩
private theorem exists_336 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 336 := by
  refine ⟨25, 311, by decide, not_squarefree_25, prime_311, by decide⟩
private theorem exists_337 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 337 := by
  refine ⟨20, 317, by decide, not_squarefree_20, prime_317, by decide⟩
private theorem exists_338 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 338 := by
  refine ⟨25, 313, by decide, not_squarefree_25, prime_313, by decide⟩
private theorem exists_339 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 339 := by
  refine ⟨8, 331, by decide, not_squarefree_8, prime_331, by decide⟩
private theorem exists_340 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 340 := by
  refine ⟨9, 331, by decide, not_squarefree_9, prime_331, by decide⟩
private theorem exists_341 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 341 := by
  refine ⟨4, 337, by decide, not_squarefree_4, prime_337, by decide⟩
private theorem exists_342 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 342 := by
  refine ⟨25, 317, by decide, not_squarefree_25, prime_317, by decide⟩
private theorem exists_343 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 343 := by
  refine ⟨12, 331, by decide, not_squarefree_12, prime_331, by decide⟩
private theorem exists_344 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 344 := by
  refine ⟨27, 317, by decide, not_squarefree_27, prime_317, by decide⟩
private theorem exists_345 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 345 := by
  refine ⟨8, 337, by decide, not_squarefree_8, prime_337, by decide⟩
private theorem exists_346 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 346 := by
  refine ⟨9, 337, by decide, not_squarefree_9, prime_337, by decide⟩
private theorem exists_347 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 347 := by
  refine ⟨16, 331, by decide, not_squarefree_16, prime_331, by decide⟩
private theorem exists_348 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 348 := by
  refine ⟨121, 227, by decide, not_squarefree_121, prime_227, by decide⟩
private theorem exists_349 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 349 := by
  refine ⟨12, 337, by decide, not_squarefree_12, prime_337, by decide⟩
private theorem exists_350 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 350 := by
  refine ⟨81, 269, by decide, not_squarefree_81, prime_269, by decide⟩
private theorem exists_351 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 351 := by
  refine ⟨4, 347, by decide, not_squarefree_4, prime_347, by decide⟩
private theorem exists_352 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 352 := by
  refine ⟨45, 307, by decide, not_squarefree_45, prime_307, by decide⟩
private theorem exists_353 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 353 := by
  refine ⟨4, 349, by decide, not_squarefree_4, prime_349, by decide⟩
private theorem exists_354 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 354 := by
  refine ⟨121, 233, by decide, not_squarefree_121, prime_233, by decide⟩
private theorem exists_355 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 355 := by
  refine ⟨8, 347, by decide, not_squarefree_8, prime_347, by decide⟩
private theorem exists_356 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 356 := by
  refine ⟨9, 347, by decide, not_squarefree_9, prime_347, by decide⟩
private theorem exists_357 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 357 := by
  refine ⟨4, 353, by decide, not_squarefree_4, prime_353, by decide⟩
private theorem exists_358 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 358 := by
  refine ⟨9, 349, by decide, not_squarefree_9, prime_349, by decide⟩
private theorem exists_359 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 359 := by
  refine ⟨12, 347, by decide, not_squarefree_12, prime_347, by decide⟩
private theorem exists_360 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 360 := by
  refine ⟨49, 311, by decide, not_squarefree_49, prime_311, by decide⟩
private theorem exists_361 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 361 := by
  refine ⟨8, 353, by decide, not_squarefree_8, prime_353, by decide⟩
private theorem exists_362 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 362 := by
  refine ⟨9, 353, by decide, not_squarefree_9, prime_353, by decide⟩
private theorem exists_363 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 363 := by
  refine ⟨4, 359, by decide, not_squarefree_4, prime_359, by decide⟩
private theorem exists_364 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 364 := by
  refine ⟨27, 337, by decide, not_squarefree_27, prime_337, by decide⟩
private theorem exists_365 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 365 := by
  refine ⟨12, 353, by decide, not_squarefree_12, prime_353, by decide⟩
private theorem exists_366 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 366 := by
  refine ⟨49, 317, by decide, not_squarefree_49, prime_317, by decide⟩
private theorem exists_367 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 367 := by
  refine ⟨8, 359, by decide, not_squarefree_8, prime_359, by decide⟩
private theorem exists_368 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 368 := by
  refine ⟨9, 359, by decide, not_squarefree_9, prime_359, by decide⟩
private theorem exists_369 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 369 := by
  refine ⟨16, 353, by decide, not_squarefree_16, prime_353, by decide⟩
private theorem exists_370 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 370 := by
  refine ⟨63, 307, by decide, not_squarefree_63, prime_307, by decide⟩
private theorem exists_371 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 371 := by
  refine ⟨4, 367, by decide, not_squarefree_4, prime_367, by decide⟩
private theorem exists_372 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 372 := by
  refine ⟨25, 347, by decide, not_squarefree_25, prime_347, by decide⟩
private theorem exists_373 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 373 := by
  refine ⟨20, 353, by decide, not_squarefree_20, prime_353, by decide⟩
private theorem exists_374 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 374 := by
  refine ⟨25, 349, by decide, not_squarefree_25, prime_349, by decide⟩
private theorem exists_375 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 375 := by
  refine ⟨8, 367, by decide, not_squarefree_8, prime_367, by decide⟩
private theorem exists_376 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 376 := by
  refine ⟨9, 367, by decide, not_squarefree_9, prime_367, by decide⟩
private theorem exists_377 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 377 := by
  refine ⟨4, 373, by decide, not_squarefree_4, prime_373, by decide⟩
private theorem exists_378 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 378 := by
  refine ⟨25, 353, by decide, not_squarefree_25, prime_353, by decide⟩
private theorem exists_379 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 379 := by
  refine ⟨12, 367, by decide, not_squarefree_12, prime_367, by decide⟩
private theorem exists_380 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 380 := by
  refine ⟨27, 353, by decide, not_squarefree_27, prime_353, by decide⟩
private theorem exists_381 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 381 := by
  refine ⟨8, 373, by decide, not_squarefree_8, prime_373, by decide⟩
private theorem exists_382 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 382 := by
  refine ⟨9, 373, by decide, not_squarefree_9, prime_373, by decide⟩
private theorem exists_383 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 383 := by
  refine ⟨4, 379, by decide, not_squarefree_4, prime_379, by decide⟩
private theorem exists_384 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 384 := by
  refine ⟨25, 359, by decide, not_squarefree_25, prime_359, by decide⟩
private theorem exists_385 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 385 := by
  refine ⟨12, 373, by decide, not_squarefree_12, prime_373, by decide⟩
private theorem exists_386 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 386 := by
  refine ⟨27, 359, by decide, not_squarefree_27, prime_359, by decide⟩
private theorem exists_387 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 387 := by
  refine ⟨4, 383, by decide, not_squarefree_4, prime_383, by decide⟩
private theorem exists_388 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 388 := by
  refine ⟨9, 379, by decide, not_squarefree_9, prime_379, by decide⟩
private theorem exists_389 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 389 := by
  refine ⟨16, 373, by decide, not_squarefree_16, prime_373, by decide⟩
private theorem exists_390 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 390 := by
  refine ⟨121, 269, by decide, not_squarefree_121, prime_269, by decide⟩
private theorem exists_391 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 391 := by
  refine ⟨8, 383, by decide, not_squarefree_8, prime_383, by decide⟩
private theorem exists_392 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 392 := by
  refine ⟨9, 383, by decide, not_squarefree_9, prime_383, by decide⟩
private theorem exists_393 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 393 := by
  refine ⟨4, 389, by decide, not_squarefree_4, prime_389, by decide⟩
private theorem exists_394 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 394 := by
  refine ⟨27, 367, by decide, not_squarefree_27, prime_367, by decide⟩
private theorem exists_395 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 395 := by
  refine ⟨12, 383, by decide, not_squarefree_12, prime_383, by decide⟩
private theorem exists_396 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 396 := by
  refine ⟨49, 347, by decide, not_squarefree_49, prime_347, by decide⟩
private theorem exists_397 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 397 := by
  refine ⟨8, 389, by decide, not_squarefree_8, prime_389, by decide⟩
private theorem exists_398 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 398 := by
  refine ⟨9, 389, by decide, not_squarefree_9, prime_389, by decide⟩
private theorem exists_399 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 399 := by
  refine ⟨16, 383, by decide, not_squarefree_16, prime_383, by decide⟩
private theorem exists_400 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 400 := by
  refine ⟨27, 373, by decide, not_squarefree_27, prime_373, by decide⟩
private theorem exists_401 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 401 := by
  refine ⟨4, 397, by decide, not_squarefree_4, prime_397, by decide⟩
private theorem exists_402 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 402 := by
  refine ⟨49, 353, by decide, not_squarefree_49, prime_353, by decide⟩
private theorem exists_403 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 403 := by
  refine ⟨20, 383, by decide, not_squarefree_20, prime_383, by decide⟩
private theorem exists_404 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 404 := by
  refine ⟨25, 379, by decide, not_squarefree_25, prime_379, by decide⟩
private theorem exists_405 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 405 := by
  refine ⟨4, 401, by decide, not_squarefree_4, prime_401, by decide⟩
private theorem exists_406 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 406 := by
  refine ⟨9, 397, by decide, not_squarefree_9, prime_397, by decide⟩
private theorem exists_407 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 407 := by
  refine ⟨18, 389, by decide, not_squarefree_18, prime_389, by decide⟩
private theorem exists_408 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 408 := by
  refine ⟨25, 383, by decide, not_squarefree_25, prime_383, by decide⟩
private theorem exists_409 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 409 := by
  refine ⟨8, 401, by decide, not_squarefree_8, prime_401, by decide⟩
private theorem exists_410 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 410 := by
  refine ⟨9, 401, by decide, not_squarefree_9, prime_401, by decide⟩
private theorem exists_411 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 411 := by
  refine ⟨28, 383, by decide, not_squarefree_28, prime_383, by decide⟩
private theorem exists_412 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 412 := by
  refine ⟨45, 367, by decide, not_squarefree_45, prime_367, by decide⟩
private theorem exists_413 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 413 := by
  refine ⟨4, 409, by decide, not_squarefree_4, prime_409, by decide⟩
private theorem exists_414 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 414 := by
  refine ⟨25, 389, by decide, not_squarefree_25, prime_389, by decide⟩
private theorem exists_415 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 415 := by
  refine ⟨18, 397, by decide, not_squarefree_18, prime_397, by decide⟩
private theorem exists_416 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 416 := by
  refine ⟨27, 389, by decide, not_squarefree_27, prime_389, by decide⟩
private theorem exists_417 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 417 := by
  refine ⟨8, 409, by decide, not_squarefree_8, prime_409, by decide⟩
private theorem exists_418 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 418 := by
  refine ⟨9, 409, by decide, not_squarefree_9, prime_409, by decide⟩
private theorem exists_419 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 419 := by
  refine ⟨18, 401, by decide, not_squarefree_18, prime_401, by decide⟩
private theorem exists_420 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 420 := by
  refine ⟨169, 251, by decide, not_squarefree_169, prime_251, by decide⟩
private theorem exists_421 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 421 := by
  refine ⟨12, 409, by decide, not_squarefree_12, prime_409, by decide⟩
private theorem exists_422 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 422 := by
  refine ⟨25, 397, by decide, not_squarefree_25, prime_397, by decide⟩
private theorem exists_423 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 423 := by
  refine ⟨4, 419, by decide, not_squarefree_4, prime_419, by decide⟩
private theorem exists_424 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 424 := by
  refine ⟨27, 397, by decide, not_squarefree_27, prime_397, by decide⟩
private theorem exists_425 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 425 := by
  refine ⟨4, 421, by decide, not_squarefree_4, prime_421, by decide⟩
private theorem exists_426 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 426 := by
  refine ⟨25, 401, by decide, not_squarefree_25, prime_401, by decide⟩
private theorem exists_427 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 427 := by
  refine ⟨8, 419, by decide, not_squarefree_8, prime_419, by decide⟩
private theorem exists_428 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 428 := by
  refine ⟨9, 419, by decide, not_squarefree_9, prime_419, by decide⟩
private theorem exists_429 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 429 := by
  refine ⟨8, 421, by decide, not_squarefree_8, prime_421, by decide⟩
private theorem exists_430 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 430 := by
  refine ⟨9, 421, by decide, not_squarefree_9, prime_421, by decide⟩
private theorem exists_431 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 431 := by
  refine ⟨12, 419, by decide, not_squarefree_12, prime_419, by decide⟩
private theorem exists_432 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 432 := by
  refine ⟨49, 383, by decide, not_squarefree_49, prime_383, by decide⟩
private theorem exists_433 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 433 := by
  refine ⟨12, 421, by decide, not_squarefree_12, prime_421, by decide⟩
private theorem exists_434 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 434 := by
  refine ⟨25, 409, by decide, not_squarefree_25, prime_409, by decide⟩
private theorem exists_435 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 435 := by
  refine ⟨4, 431, by decide, not_squarefree_4, prime_431, by decide⟩
private theorem exists_436 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 436 := by
  refine ⟨27, 409, by decide, not_squarefree_27, prime_409, by decide⟩
private theorem exists_437 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 437 := by
  refine ⟨4, 433, by decide, not_squarefree_4, prime_433, by decide⟩
private theorem exists_438 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 438 := by
  refine ⟨49, 389, by decide, not_squarefree_49, prime_389, by decide⟩
private theorem exists_439 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 439 := by
  refine ⟨8, 431, by decide, not_squarefree_8, prime_431, by decide⟩
private theorem exists_440 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 440 := by
  refine ⟨9, 431, by decide, not_squarefree_9, prime_431, by decide⟩
private theorem exists_441 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 441 := by
  refine ⟨8, 433, by decide, not_squarefree_8, prime_433, by decide⟩
private theorem exists_442 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 442 := by
  refine ⟨9, 433, by decide, not_squarefree_9, prime_433, by decide⟩
private theorem exists_443 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 443 := by
  refine ⟨4, 439, by decide, not_squarefree_4, prime_439, by decide⟩
private theorem exists_444 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 444 := by
  refine ⟨25, 419, by decide, not_squarefree_25, prime_419, by decide⟩
private theorem exists_445 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 445 := by
  refine ⟨12, 433, by decide, not_squarefree_12, prime_433, by decide⟩
private theorem exists_446 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 446 := by
  refine ⟨25, 421, by decide, not_squarefree_25, prime_421, by decide⟩
private theorem exists_447 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 447 := by
  refine ⟨4, 443, by decide, not_squarefree_4, prime_443, by decide⟩
private theorem exists_448 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 448 := by
  refine ⟨9, 439, by decide, not_squarefree_9, prime_439, by decide⟩
private theorem exists_449 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 449 := by
  refine ⟨16, 433, by decide, not_squarefree_16, prime_433, by decide⟩
private theorem exists_450 :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = 450 := by
  refine ⟨49, 401, by decide, not_squarefree_49, prime_401, by decide⟩

private theorem exists_block_301_320 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 320) (h24 : 24 < n) :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = n := by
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
private theorem exists_block_321_340 (n : ℕ) (hlo : 321 ≤ n) (hhi : n ≤ 340) (h24 : 24 < n) :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = n := by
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
private theorem exists_block_341_360 (n : ℕ) (hlo : 341 ≤ n) (hhi : n ≤ 360) (h24 : 24 < n) :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = n := by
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
private theorem exists_block_361_380 (n : ℕ) (hlo : 361 ≤ n) (hhi : n ≤ 380) (h24 : 24 < n) :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = n := by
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
private theorem exists_block_381_400 (n : ℕ) (hlo : 381 ≤ n) (hhi : n ≤ 400) (h24 : 24 < n) :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = n := by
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
private theorem exists_block_401_420 (n : ℕ) (hlo : 401 ≤ n) (hhi : n ≤ 420) (h24 : 24 < n) :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = n := by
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
private theorem exists_block_421_440 (n : ℕ) (hlo : 421 ≤ n) (hhi : n ≤ 440) (h24 : 24 < n) :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = n := by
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
private theorem exists_block_441_450 (n : ℕ) (hlo : 441 ≤ n) (hhi : n ≤ 450) (h24 : 24 < n) :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = n := by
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

private theorem exists_of_range (n : ℕ) (hn : 300 < n) (hN : n ≤ 450) (h24 : 24 < n) :
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = n := by
  have hlo : 301 ≤ n := Nat.succ_le_of_lt hn
  have hhi : n ≤ 450 := hN
  rcases Nat.lt_or_ge n 321 with hcut321 | hcut321
  · exact exists_block_301_320 n hlo (Nat.lt_succ_iff.mp hcut321) h24
  rcases Nat.lt_or_ge n 341 with hcut341 | hcut341
  · exact exists_block_321_340 n hcut321 (Nat.lt_succ_iff.mp hcut341) h24
  rcases Nat.lt_or_ge n 361 with hcut361 | hcut361
  · exact exists_block_341_360 n hcut341 (Nat.lt_succ_iff.mp hcut361) h24
  rcases Nat.lt_or_ge n 381 with hcut381 | hcut381
  · exact exists_block_361_380 n hcut361 (Nat.lt_succ_iff.mp hcut381) h24
  rcases Nat.lt_or_ge n 401 with hcut401 | hcut401
  · exact exists_block_381_400 n hcut381 (Nat.lt_succ_iff.mp hcut401) h24
  rcases Nat.lt_or_ge n 421 with hcut421 | hcut421
  · exact exists_block_401_420 n hcut401 (Nat.lt_succ_iff.mp hcut421) h24
  rcases Nat.lt_or_ge n 441 with hcut441 | hcut441
  · exact exists_block_421_440 n hcut421 (Nat.lt_succ_iff.mp hcut441) h24
  exact exists_block_441_450 n hcut441 hhi h24

def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 450 → 24 < n →
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = n

def H2 : Prop :=
  ∀ n : ℕ, 450 < n → 24 < n →
    ∃ k p : ℕ, 0 < k ∧ ¬ Squarefree k ∧ p.Prime ∧ k + p = n

theorem H1_holds : H1 := by
  intro n hn hN h24
  exact exists_of_range n hn hN h24

theorem main : H1 → H2 → OMA.R_oeis_a394500_R1.H2 := by
  intro h1 h2 n hn h24
  rcases Nat.lt_or_ge 450 n with h | h
  · exact h2 n h h24
  · exact h1 n hn h h24

end OMA.R_oeis_a394500_R1_H2_R1

