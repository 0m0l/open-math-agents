import OMAReductions.R_oeis_a275001_R1
import Mathlib

/-
  Every n with 300 < n ≤ 450 is a sum of at most 8 squares of primes.
-/

namespace OMA.R_oeis_a275001_R1_H2_R1

private theorem exists_301 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 301 :=
  ⟨4, by norm_num, ![2, 2, 2, 17], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_302 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 302 :=
  ⟨3, by norm_num, ![2, 3, 17], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_303 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 303 :=
  ⟨4, by norm_num, ![2, 3, 11, 13], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_304 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 304 :=
  ⟨7, by norm_num, ![2, 2, 2, 5, 7, 7, 13], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_305 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 305 :=
  ⟨5, by norm_num, ![2, 2, 2, 2, 17], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_306 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 306 :=
  ⟨4, by norm_num, ![2, 2, 3, 17], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_307 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 307 :=
  ⟨3, by norm_num, ![3, 3, 17], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_308 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 308 :=
  ⟨4, by norm_num, ![3, 3, 11, 13], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_309 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 309 :=
  ⟨6, by norm_num, ![2, 2, 2, 2, 2, 17], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_310 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 310 :=
  ⟨5, by norm_num, ![2, 2, 2, 3, 17], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_311 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 311 :=
  ⟨4, by norm_num, ![2, 3, 3, 17], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_312 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 312 :=
  ⟨5, by norm_num, ![2, 3, 3, 11, 13], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_313 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 313 :=
  ⟨7, by norm_num, ![2, 2, 2, 2, 2, 2, 17], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_314 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 314 :=
  ⟨2, by norm_num, ![5, 17], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_315 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 315 :=
  ⟨5, by norm_num, ![2, 2, 3, 3, 17], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_316 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 316 :=
  ⟨4, by norm_num, ![3, 3, 3, 17], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_317 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 317 :=
  ⟨8, by norm_num, ![2, 2, 2, 2, 2, 2, 2, 17], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_318 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 318 :=
  ⟨3, by norm_num, ![2, 5, 17], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_319 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 319 :=
  ⟨6, by norm_num, ![2, 2, 2, 3, 3, 17], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_320 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 320 :=
  ⟨5, by norm_num, ![2, 3, 3, 3, 17], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_321 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 321 :=
  ⟨6, by norm_num, ![2, 3, 3, 3, 11, 13], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_322 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 322 :=
  ⟨4, by norm_num, ![2, 2, 5, 17], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_323 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 323 :=
  ⟨3, by norm_num, ![3, 5, 17], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_324 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 324 :=
  ⟨6, by norm_num, ![2, 2, 3, 3, 3, 17], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_325 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 325 :=
  ⟨5, by norm_num, ![3, 3, 3, 3, 17], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_326 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 326 :=
  ⟨5, by norm_num, ![2, 2, 2, 5, 17], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_327 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 327 :=
  ⟨4, by norm_num, ![2, 3, 5, 17], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_328 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 328 :=
  ⟨7, by norm_num, ![2, 2, 2, 3, 3, 3, 17], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_329 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 329 :=
  ⟨6, by norm_num, ![2, 3, 3, 3, 3, 17], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_330 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 330 :=
  ⟨6, by norm_num, ![2, 2, 2, 2, 5, 17], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_331 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 331 :=
  ⟨5, by norm_num, ![2, 2, 3, 5, 17], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_332 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 332 :=
  ⟨4, by norm_num, ![3, 3, 5, 17], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_333 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 333 :=
  ⟨7, by norm_num, ![2, 2, 3, 3, 3, 3, 17], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_334 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 334 :=
  ⟨7, by norm_num, ![2, 2, 2, 2, 2, 5, 17], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_335 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 335 :=
  ⟨6, by norm_num, ![2, 2, 2, 3, 5, 17], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_336 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 336 :=
  ⟨5, by norm_num, ![2, 3, 3, 5, 17], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_337 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 337 :=
  ⟨8, by norm_num, ![2, 2, 2, 3, 3, 3, 3, 17], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_338 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 338 :=
  ⟨2, by norm_num, ![7, 17], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_339 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 339 :=
  ⟨3, by norm_num, ![5, 5, 17], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_340 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 340 :=
  ⟨6, by norm_num, ![2, 2, 3, 3, 5, 17], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_341 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 341 :=
  ⟨5, by norm_num, ![3, 3, 3, 5, 17], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_342 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 342 :=
  ⟨3, by norm_num, ![2, 7, 17], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_343 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 343 :=
  ⟨4, by norm_num, ![2, 5, 5, 17], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_344 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 344 :=
  ⟨7, by norm_num, ![2, 2, 2, 3, 3, 5, 17], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_345 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 345 :=
  ⟨6, by norm_num, ![2, 3, 3, 3, 5, 17], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_346 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 346 :=
  ⟨4, by norm_num, ![2, 2, 7, 17], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_347 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 347 :=
  ⟨3, by norm_num, ![3, 7, 17], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_348 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 348 :=
  ⟨4, by norm_num, ![3, 5, 5, 17], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_349 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 349 :=
  ⟨7, by norm_num, ![2, 2, 3, 3, 3, 5, 17], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_350 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 350 :=
  ⟨5, by norm_num, ![2, 2, 2, 7, 17], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_351 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 351 :=
  ⟨4, by norm_num, ![2, 3, 7, 17], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_352 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 352 :=
  ⟨5, by norm_num, ![2, 3, 5, 5, 17], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_353 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 353 :=
  ⟨8, by norm_num, ![2, 2, 2, 3, 3, 3, 5, 17], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_354 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 354 :=
  ⟨6, by norm_num, ![2, 2, 2, 2, 7, 17], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_355 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 355 :=
  ⟨5, by norm_num, ![2, 2, 3, 7, 17], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_356 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 356 :=
  ⟨4, by norm_num, ![3, 3, 7, 17], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_357 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 357 :=
  ⟨5, by norm_num, ![3, 3, 5, 5, 17], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_358 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 358 :=
  ⟨7, by norm_num, ![2, 2, 2, 2, 2, 7, 17], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_359 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 359 :=
  ⟨6, by norm_num, ![2, 2, 2, 3, 7, 17], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_360 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 360 :=
  ⟨5, by norm_num, ![2, 3, 3, 7, 17], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_361 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 361 :=
  ⟨1, by norm_num, ![19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_362 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 362 :=
  ⟨8, by norm_num, ![2, 2, 2, 2, 2, 2, 7, 17], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_363 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 363 :=
  ⟨3, by norm_num, ![5, 7, 17], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_364 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 364 :=
  ⟨6, by norm_num, ![2, 2, 3, 3, 7, 17], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_365 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 365 :=
  ⟨2, by norm_num, ![2, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_366 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 366 :=
  ⟨6, by norm_num, ![3, 3, 3, 5, 5, 17], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_367 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 367 :=
  ⟨4, by norm_num, ![2, 5, 7, 17], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_368 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 368 :=
  ⟨7, by norm_num, ![2, 2, 2, 3, 3, 7, 17], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_369 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 369 :=
  ⟨3, by norm_num, ![2, 2, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_370 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 370 :=
  ⟨2, by norm_num, ![3, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_371 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 371 :=
  ⟨5, by norm_num, ![2, 2, 5, 7, 17], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_372 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 372 :=
  ⟨4, by norm_num, ![3, 5, 7, 17], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_373 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 373 :=
  ⟨4, by norm_num, ![2, 2, 2, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_374 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 374 :=
  ⟨3, by norm_num, ![2, 3, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_375 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 375 :=
  ⟨6, by norm_num, ![2, 2, 2, 5, 7, 17], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_376 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 376 :=
  ⟨5, by norm_num, ![2, 3, 5, 7, 17], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_377 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 377 :=
  ⟨5, by norm_num, ![2, 2, 2, 2, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_378 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 378 :=
  ⟨4, by norm_num, ![2, 2, 3, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_379 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 379 :=
  ⟨3, by norm_num, ![3, 3, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_380 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 380 :=
  ⟨6, by norm_num, ![2, 2, 3, 5, 7, 17], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_381 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 381 :=
  ⟨6, by norm_num, ![2, 2, 2, 2, 2, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_382 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 382 :=
  ⟨5, by norm_num, ![2, 2, 2, 3, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_383 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 383 :=
  ⟨4, by norm_num, ![2, 3, 3, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_384 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 384 :=
  ⟨7, by norm_num, ![2, 2, 2, 3, 5, 7, 17], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_385 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 385 :=
  ⟨7, by norm_num, ![2, 2, 2, 2, 2, 2, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_386 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 386 :=
  ⟨2, by norm_num, ![5, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_387 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 387 :=
  ⟨5, by norm_num, ![2, 2, 3, 3, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_388 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 388 :=
  ⟨4, by norm_num, ![3, 3, 3, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_389 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 389 :=
  ⟨8, by norm_num, ![2, 2, 2, 2, 2, 2, 2, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_390 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 390 :=
  ⟨3, by norm_num, ![2, 5, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_391 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 391 :=
  ⟨6, by norm_num, ![2, 2, 2, 3, 3, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_392 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 392 :=
  ⟨5, by norm_num, ![2, 3, 3, 3, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_393 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 393 :=
  ⟨8, by norm_num, ![2, 2, 2, 3, 3, 5, 7, 17], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_394 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 394 :=
  ⟨4, by norm_num, ![2, 2, 5, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_395 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 395 :=
  ⟨3, by norm_num, ![3, 5, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_396 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 396 :=
  ⟨6, by norm_num, ![2, 2, 3, 3, 3, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_397 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 397 :=
  ⟨5, by norm_num, ![3, 3, 3, 3, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_398 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 398 :=
  ⟨5, by norm_num, ![2, 2, 2, 5, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_399 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 399 :=
  ⟨4, by norm_num, ![2, 3, 5, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_400 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 400 :=
  ⟨7, by norm_num, ![2, 2, 2, 3, 3, 3, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_401 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 401 :=
  ⟨6, by norm_num, ![2, 3, 3, 3, 3, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_402 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 402 :=
  ⟨6, by norm_num, ![2, 2, 2, 2, 5, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_403 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 403 :=
  ⟨5, by norm_num, ![2, 2, 3, 5, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_404 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 404 :=
  ⟨4, by norm_num, ![3, 3, 5, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_405 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 405 :=
  ⟨7, by norm_num, ![2, 2, 3, 3, 3, 3, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_406 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 406 :=
  ⟨7, by norm_num, ![2, 2, 2, 2, 2, 5, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_407 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 407 :=
  ⟨6, by norm_num, ![2, 2, 2, 3, 5, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_408 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 408 :=
  ⟨5, by norm_num, ![2, 3, 3, 5, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_409 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 409 :=
  ⟨8, by norm_num, ![2, 2, 2, 3, 3, 3, 3, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_410 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 410 :=
  ⟨2, by norm_num, ![7, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_411 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 411 :=
  ⟨3, by norm_num, ![5, 5, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_412 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 412 :=
  ⟨6, by norm_num, ![2, 2, 3, 3, 5, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_413 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 413 :=
  ⟨5, by norm_num, ![3, 3, 3, 5, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_414 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 414 :=
  ⟨3, by norm_num, ![2, 7, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_415 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 415 :=
  ⟨4, by norm_num, ![2, 5, 5, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_416 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 416 :=
  ⟨7, by norm_num, ![2, 2, 2, 3, 3, 5, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_417 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 417 :=
  ⟨6, by norm_num, ![2, 3, 3, 3, 5, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_418 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 418 :=
  ⟨4, by norm_num, ![2, 2, 7, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_419 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 419 :=
  ⟨3, by norm_num, ![3, 7, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_420 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 420 :=
  ⟨4, by norm_num, ![3, 5, 5, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_421 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 421 :=
  ⟨7, by norm_num, ![2, 2, 3, 3, 3, 5, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_422 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 422 :=
  ⟨5, by norm_num, ![2, 2, 2, 7, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_423 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 423 :=
  ⟨4, by norm_num, ![2, 3, 7, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_424 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 424 :=
  ⟨5, by norm_num, ![2, 3, 5, 5, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_425 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 425 :=
  ⟨8, by norm_num, ![2, 2, 2, 3, 3, 3, 5, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_426 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 426 :=
  ⟨6, by norm_num, ![2, 2, 2, 2, 7, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_427 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 427 :=
  ⟨5, by norm_num, ![2, 2, 3, 7, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_428 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 428 :=
  ⟨4, by norm_num, ![3, 3, 7, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_429 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 429 :=
  ⟨5, by norm_num, ![3, 3, 5, 5, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_430 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 430 :=
  ⟨7, by norm_num, ![2, 2, 2, 2, 2, 7, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_431 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 431 :=
  ⟨6, by norm_num, ![2, 2, 2, 3, 7, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_432 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 432 :=
  ⟨5, by norm_num, ![2, 3, 3, 7, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_433 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 433 :=
  ⟨6, by norm_num, ![2, 3, 3, 5, 5, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_434 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 434 :=
  ⟨8, by norm_num, ![2, 2, 2, 2, 2, 2, 7, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_435 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 435 :=
  ⟨3, by norm_num, ![5, 7, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_436 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 436 :=
  ⟨6, by norm_num, ![2, 2, 3, 3, 7, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_437 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 437 :=
  ⟨5, by norm_num, ![3, 3, 3, 7, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_438 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 438 :=
  ⟨6, by norm_num, ![3, 3, 3, 5, 5, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_439 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 439 :=
  ⟨4, by norm_num, ![2, 5, 7, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_440 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 440 :=
  ⟨7, by norm_num, ![2, 2, 2, 3, 3, 7, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_441 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 441 :=
  ⟨6, by norm_num, ![2, 3, 3, 3, 7, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_442 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 442 :=
  ⟨7, by norm_num, ![2, 3, 3, 3, 5, 5, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_443 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 443 :=
  ⟨5, by norm_num, ![2, 2, 5, 7, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_444 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 444 :=
  ⟨4, by norm_num, ![3, 5, 7, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_445 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 445 :=
  ⟨7, by norm_num, ![2, 2, 3, 3, 3, 7, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_446 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 446 :=
  ⟨6, by norm_num, ![3, 3, 3, 3, 7, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_447 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 447 :=
  ⟨6, by norm_num, ![2, 2, 2, 5, 7, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_448 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 448 :=
  ⟨5, by norm_num, ![2, 3, 5, 7, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_449 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 449 :=
  ⟨8, by norm_num, ![2, 2, 2, 3, 3, 3, 7, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_450 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 450 :=
  ⟨7, by norm_num, ![2, 3, 3, 3, 3, 7, 19], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_block_301_320 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 320) :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = n := by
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
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = n := by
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
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = n := by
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
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = n := by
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
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = n := by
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
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = n := by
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
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = n := by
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
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = n := by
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
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = n := by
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
  ∀ n : ℕ, 300 < n → n ≤ 450 →
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = n

def H2 : Prop :=
  ∀ n : ℕ, 450 < n →
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = n

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a275001_R1.H2 := by
  intro h1 h2 n hn h23
  rcases Nat.lt_or_ge 450 n with h | h
  · exact h2 n h
  · exact h1 n hn h

end OMA.R_oeis_a275001_R1_H2_R1
