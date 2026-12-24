import OMAReductions.R_oeis_a232109_R1_H2_R1
import Mathlib

/-
  Every m with 333 ≤ m ≤ 482 satisfies A232109 H3.
  The leftover is every m > 482.
-/

namespace OMA.R_oeis_a232109_R1_H2_R1_H3_R1

private theorem exists_333 (_ : ¬ (3 * 333 + 2).Prime) (_ : ¬ (3 * 333 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 333 ∧ (6 * k + 7).Prime ∧ (3 * 333 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_334 (_ : ¬ (3 * 334 + 2).Prime) (_ : ¬ (3 * 334 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 334 ∧ (6 * k + 7).Prime ∧ (3 * 334 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_335 (_ : ¬ (3 * 335 + 2).Prime) (_ : ¬ (3 * 335 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 335 ∧ (6 * k + 7).Prime ∧ (3 * 335 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_336 (_ : ¬ (3 * 336 + 2).Prime) (h2 : ¬ (3 * 336 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 336 ∧ (6 * k + 7).Prime ∧ (3 * 336 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_337 (h1 : ¬ (3 * 337 + 2).Prime) (_ : ¬ (3 * 337 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 337 ∧ (6 * k + 7).Prime ∧ (3 * 337 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_338 (_ : ¬ (3 * 338 + 2).Prime) (h2 : ¬ (3 * 338 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 338 ∧ (6 * k + 7).Prime ∧ (3 * 338 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_339 (h1 : ¬ (3 * 339 + 2).Prime) (_ : ¬ (3 * 339 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 339 ∧ (6 * k + 7).Prime ∧ (3 * 339 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_340 (_ : ¬ (3 * 340 + 2).Prime) (_ : ¬ (3 * 340 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 340 ∧ (6 * k + 7).Prime ∧ (3 * 340 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨16, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_341 (_ : ¬ (3 * 341 + 2).Prime) (_ : ¬ (3 * 341 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 341 ∧ (6 * k + 7).Prime ∧ (3 * 341 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_342 (_ : ¬ (3 * 342 + 2).Prime) (h2 : ¬ (3 * 342 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 342 ∧ (6 * k + 7).Prime ∧ (3 * 342 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_343 (h1 : ¬ (3 * 343 + 2).Prime) (_ : ¬ (3 * 343 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 343 ∧ (6 * k + 7).Prime ∧ (3 * 343 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_344 (_ : ¬ (3 * 344 + 2).Prime) (_ : ¬ (3 * 344 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 344 ∧ (6 * k + 7).Prime ∧ (3 * 344 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_345 (_ : ¬ (3 * 345 + 2).Prime) (_ : ¬ (3 * 345 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 345 ∧ (6 * k + 7).Prime ∧ (3 * 345 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_346 (_ : ¬ (3 * 346 + 2).Prime) (_ : ¬ (3 * 346 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 346 ∧ (6 * k + 7).Prime ∧ (3 * 346 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_347 (_ : ¬ (3 * 347 + 2).Prime) (_ : ¬ (3 * 347 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 347 ∧ (6 * k + 7).Prime ∧ (3 * 347 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_348 (_ : ¬ (3 * 348 + 2).Prime) (h2 : ¬ (3 * 348 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 348 ∧ (6 * k + 7).Prime ∧ (3 * 348 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_349 (h1 : ¬ (3 * 349 + 2).Prime) (_ : ¬ (3 * 349 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 349 ∧ (6 * k + 7).Prime ∧ (3 * 349 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_350 (_ : ¬ (3 * 350 + 2).Prime) (_ : ¬ (3 * 350 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 350 ∧ (6 * k + 7).Prime ∧ (3 * 350 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_351 (_ : ¬ (3 * 351 + 2).Prime) (_ : ¬ (3 * 351 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 351 ∧ (6 * k + 7).Prime ∧ (3 * 351 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_352 (_ : ¬ (3 * 352 + 2).Prime) (h2 : ¬ (3 * 352 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 352 ∧ (6 * k + 7).Prime ∧ (3 * 352 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_353 (h1 : ¬ (3 * 353 + 2).Prime) (_ : ¬ (3 * 353 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 353 ∧ (6 * k + 7).Prime ∧ (3 * 353 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_354 (_ : ¬ (3 * 354 + 2).Prime) (_ : ¬ (3 * 354 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 354 ∧ (6 * k + 7).Prime ∧ (3 * 354 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_355 (_ : ¬ (3 * 355 + 2).Prime) (_ : ¬ (3 * 355 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 355 ∧ (6 * k + 7).Prime ∧ (3 * 355 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_356 (_ : ¬ (3 * 356 + 2).Prime) (_ : ¬ (3 * 356 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 356 ∧ (6 * k + 7).Prime ∧ (3 * 356 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_357 (_ : ¬ (3 * 357 + 2).Prime) (_ : ¬ (3 * 357 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 357 ∧ (6 * k + 7).Prime ∧ (3 * 357 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_358 (_ : ¬ (3 * 358 + 2).Prime) (_ : ¬ (3 * 358 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 358 ∧ (6 * k + 7).Prime ∧ (3 * 358 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_359 (_ : ¬ (3 * 359 + 2).Prime) (_ : ¬ (3 * 359 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 359 ∧ (6 * k + 7).Prime ∧ (3 * 359 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_360 (_ : ¬ (3 * 360 + 2).Prime) (_ : ¬ (3 * 360 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 360 ∧ (6 * k + 7).Prime ∧ (3 * 360 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_361 (_ : ¬ (3 * 361 + 2).Prime) (_ : ¬ (3 * 361 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 361 ∧ (6 * k + 7).Prime ∧ (3 * 361 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_362 (_ : ¬ (3 * 362 + 2).Prime) (h2 : ¬ (3 * 362 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 362 ∧ (6 * k + 7).Prime ∧ (3 * 362 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_363 (h1 : ¬ (3 * 363 + 2).Prime) (_ : ¬ (3 * 363 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 363 ∧ (6 * k + 7).Prime ∧ (3 * 363 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_364 (_ : ¬ (3 * 364 + 2).Prime) (h2 : ¬ (3 * 364 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 364 ∧ (6 * k + 7).Prime ∧ (3 * 364 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_365 (h1 : ¬ (3 * 365 + 2).Prime) (_ : ¬ (3 * 365 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 365 ∧ (6 * k + 7).Prime ∧ (3 * 365 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_366 (_ : ¬ (3 * 366 + 2).Prime) (h2 : ¬ (3 * 366 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 366 ∧ (6 * k + 7).Prime ∧ (3 * 366 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_367 (h1 : ¬ (3 * 367 + 2).Prime) (_ : ¬ (3 * 367 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 367 ∧ (6 * k + 7).Prime ∧ (3 * 367 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_368 (_ : ¬ (3 * 368 + 2).Prime) (h2 : ¬ (3 * 368 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 368 ∧ (6 * k + 7).Prime ∧ (3 * 368 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_369 (h1 : ¬ (3 * 369 + 2).Prime) (_ : ¬ (3 * 369 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 369 ∧ (6 * k + 7).Prime ∧ (3 * 369 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_370 (_ : ¬ (3 * 370 + 2).Prime) (_ : ¬ (3 * 370 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 370 ∧ (6 * k + 7).Prime ∧ (3 * 370 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_371 (_ : ¬ (3 * 371 + 2).Prime) (_ : ¬ (3 * 371 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 371 ∧ (6 * k + 7).Prime ∧ (3 * 371 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_372 (_ : ¬ (3 * 372 + 2).Prime) (_ : ¬ (3 * 372 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 372 ∧ (6 * k + 7).Prime ∧ (3 * 372 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_373 (_ : ¬ (3 * 373 + 2).Prime) (_ : ¬ (3 * 373 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 373 ∧ (6 * k + 7).Prime ∧ (3 * 373 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨22, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_374 (_ : ¬ (3 * 374 + 2).Prime) (_ : ¬ (3 * 374 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 374 ∧ (6 * k + 7).Prime ∧ (3 * 374 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_375 (_ : ¬ (3 * 375 + 2).Prime) (_ : ¬ (3 * 375 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 375 ∧ (6 * k + 7).Prime ∧ (3 * 375 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_376 (_ : ¬ (3 * 376 + 2).Prime) (_ : ¬ (3 * 376 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 376 ∧ (6 * k + 7).Prime ∧ (3 * 376 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_377 (_ : ¬ (3 * 377 + 2).Prime) (_ : ¬ (3 * 377 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 377 ∧ (6 * k + 7).Prime ∧ (3 * 377 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨26, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_378 (_ : ¬ (3 * 378 + 2).Prime) (_ : ¬ (3 * 378 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 378 ∧ (6 * k + 7).Prime ∧ (3 * 378 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_379 (_ : ¬ (3 * 379 + 2).Prime) (_ : ¬ (3 * 379 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 379 ∧ (6 * k + 7).Prime ∧ (3 * 379 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_380 (_ : ¬ (3 * 380 + 2).Prime) (_ : ¬ (3 * 380 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 380 ∧ (6 * k + 7).Prime ∧ (3 * 380 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨16, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_381 (_ : ¬ (3 * 381 + 2).Prime) (_ : ¬ (3 * 381 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 381 ∧ (6 * k + 7).Prime ∧ (3 * 381 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_382 (_ : ¬ (3 * 382 + 2).Prime) (h2 : ¬ (3 * 382 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 382 ∧ (6 * k + 7).Prime ∧ (3 * 382 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_383 (h1 : ¬ (3 * 383 + 2).Prime) (_ : ¬ (3 * 383 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 383 ∧ (6 * k + 7).Prime ∧ (3 * 383 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_384 (_ : ¬ (3 * 384 + 2).Prime) (_ : ¬ (3 * 384 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 384 ∧ (6 * k + 7).Prime ∧ (3 * 384 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_385 (_ : ¬ (3 * 385 + 2).Prime) (_ : ¬ (3 * 385 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 385 ∧ (6 * k + 7).Prime ∧ (3 * 385 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_386 (_ : ¬ (3 * 386 + 2).Prime) (h2 : ¬ (3 * 386 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 386 ∧ (6 * k + 7).Prime ∧ (3 * 386 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_387 (h1 : ¬ (3 * 387 + 2).Prime) (_ : ¬ (3 * 387 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 387 ∧ (6 * k + 7).Prime ∧ (3 * 387 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_388 (_ : ¬ (3 * 388 + 2).Prime) (_ : ¬ (3 * 388 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 388 ∧ (6 * k + 7).Prime ∧ (3 * 388 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_389 (_ : ¬ (3 * 389 + 2).Prime) (_ : ¬ (3 * 389 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 389 ∧ (6 * k + 7).Prime ∧ (3 * 389 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_390 (_ : ¬ (3 * 390 + 2).Prime) (_ : ¬ (3 * 390 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 390 ∧ (6 * k + 7).Prime ∧ (3 * 390 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_391 (_ : ¬ (3 * 391 + 2).Prime) (_ : ¬ (3 * 391 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 391 ∧ (6 * k + 7).Prime ∧ (3 * 391 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨67, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_392 (_ : ¬ (3 * 392 + 2).Prime) (h2 : ¬ (3 * 392 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 392 ∧ (6 * k + 7).Prime ∧ (3 * 392 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_393 (h1 : ¬ (3 * 393 + 2).Prime) (_ : ¬ (3 * 393 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 393 ∧ (6 * k + 7).Prime ∧ (3 * 393 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_394 (_ : ¬ (3 * 394 + 2).Prime) (h2 : ¬ (3 * 394 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 394 ∧ (6 * k + 7).Prime ∧ (3 * 394 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_395 (h1 : ¬ (3 * 395 + 2).Prime) (_ : ¬ (3 * 395 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 395 ∧ (6 * k + 7).Prime ∧ (3 * 395 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_396 (_ : ¬ (3 * 396 + 2).Prime) (h2 : ¬ (3 * 396 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 396 ∧ (6 * k + 7).Prime ∧ (3 * 396 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_397 (h1 : ¬ (3 * 397 + 2).Prime) (_ : ¬ (3 * 397 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 397 ∧ (6 * k + 7).Prime ∧ (3 * 397 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_398 (_ : ¬ (3 * 398 + 2).Prime) (_ : ¬ (3 * 398 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 398 ∧ (6 * k + 7).Prime ∧ (3 * 398 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_399 (_ : ¬ (3 * 399 + 2).Prime) (_ : ¬ (3 * 399 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 399 ∧ (6 * k + 7).Prime ∧ (3 * 399 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_400 (_ : ¬ (3 * 400 + 2).Prime) (_ : ¬ (3 * 400 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 400 ∧ (6 * k + 7).Prime ∧ (3 * 400 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_401 (_ : ¬ (3 * 401 + 2).Prime) (_ : ¬ (3 * 401 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 401 ∧ (6 * k + 7).Prime ∧ (3 * 401 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_402 (_ : ¬ (3 * 402 + 2).Prime) (_ : ¬ (3 * 402 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 402 ∧ (6 * k + 7).Prime ∧ (3 * 402 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_403 (_ : ¬ (3 * 403 + 2).Prime) (_ : ¬ (3 * 403 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 403 ∧ (6 * k + 7).Prime ∧ (3 * 403 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨15, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_404 (_ : ¬ (3 * 404 + 2).Prime) (h2 : ¬ (3 * 404 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 404 ∧ (6 * k + 7).Prime ∧ (3 * 404 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_405 (h1 : ¬ (3 * 405 + 2).Prime) (_ : ¬ (3 * 405 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 405 ∧ (6 * k + 7).Prime ∧ (3 * 405 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_406 (_ : ¬ (3 * 406 + 2).Prime) (h2 : ¬ (3 * 406 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 406 ∧ (6 * k + 7).Prime ∧ (3 * 406 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_407 (h1 : ¬ (3 * 407 + 2).Prime) (_ : ¬ (3 * 407 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 407 ∧ (6 * k + 7).Prime ∧ (3 * 407 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_408 (_ : ¬ (3 * 408 + 2).Prime) (h2 : ¬ (3 * 408 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 408 ∧ (6 * k + 7).Prime ∧ (3 * 408 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_409 (h1 : ¬ (3 * 409 + 2).Prime) (_ : ¬ (3 * 409 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 409 ∧ (6 * k + 7).Prime ∧ (3 * 409 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_410 (_ : ¬ (3 * 410 + 2).Prime) (_ : ¬ (3 * 410 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 410 ∧ (6 * k + 7).Prime ∧ (3 * 410 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_411 (_ : ¬ (3 * 411 + 2).Prime) (_ : ¬ (3 * 411 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 411 ∧ (6 * k + 7).Prime ∧ (3 * 411 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨22, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_412 (_ : ¬ (3 * 412 + 2).Prime) (_ : ¬ (3 * 412 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 412 ∧ (6 * k + 7).Prime ∧ (3 * 412 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_413 (_ : ¬ (3 * 413 + 2).Prime) (_ : ¬ (3 * 413 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 413 ∧ (6 * k + 7).Prime ∧ (3 * 413 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_414 (_ : ¬ (3 * 414 + 2).Prime) (_ : ¬ (3 * 414 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 414 ∧ (6 * k + 7).Prime ∧ (3 * 414 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_415 (_ : ¬ (3 * 415 + 2).Prime) (_ : ¬ (3 * 415 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 415 ∧ (6 * k + 7).Prime ∧ (3 * 415 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_416 (_ : ¬ (3 * 416 + 2).Prime) (_ : ¬ (3 * 416 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 416 ∧ (6 * k + 7).Prime ∧ (3 * 416 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨20, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_417 (_ : ¬ (3 * 417 + 2).Prime) (_ : ¬ (3 * 417 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 417 ∧ (6 * k + 7).Prime ∧ (3 * 417 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_418 (_ : ¬ (3 * 418 + 2).Prime) (h2 : ¬ (3 * 418 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 418 ∧ (6 * k + 7).Prime ∧ (3 * 418 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_419 (h1 : ¬ (3 * 419 + 2).Prime) (_ : ¬ (3 * 419 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 419 ∧ (6 * k + 7).Prime ∧ (3 * 419 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_420 (_ : ¬ (3 * 420 + 2).Prime) (_ : ¬ (3 * 420 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 420 ∧ (6 * k + 7).Prime ∧ (3 * 420 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_421 (_ : ¬ (3 * 421 + 2).Prime) (_ : ¬ (3 * 421 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 421 ∧ (6 * k + 7).Prime ∧ (3 * 421 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_422 (_ : ¬ (3 * 422 + 2).Prime) (_ : ¬ (3 * 422 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 422 ∧ (6 * k + 7).Prime ∧ (3 * 422 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_423 (_ : ¬ (3 * 423 + 2).Prime) (_ : ¬ (3 * 423 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 423 ∧ (6 * k + 7).Prime ∧ (3 * 423 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_424 (_ : ¬ (3 * 424 + 2).Prime) (h2 : ¬ (3 * 424 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 424 ∧ (6 * k + 7).Prime ∧ (3 * 424 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_425 (h1 : ¬ (3 * 425 + 2).Prime) (_ : ¬ (3 * 425 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 425 ∧ (6 * k + 7).Prime ∧ (3 * 425 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_426 (_ : ¬ (3 * 426 + 2).Prime) (h2 : ¬ (3 * 426 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 426 ∧ (6 * k + 7).Prime ∧ (3 * 426 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_427 (h1 : ¬ (3 * 427 + 2).Prime) (_ : ¬ (3 * 427 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 427 ∧ (6 * k + 7).Prime ∧ (3 * 427 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_428 (_ : ¬ (3 * 428 + 2).Prime) (h2 : ¬ (3 * 428 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 428 ∧ (6 * k + 7).Prime ∧ (3 * 428 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_429 (h1 : ¬ (3 * 429 + 2).Prime) (_ : ¬ (3 * 429 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 429 ∧ (6 * k + 7).Prime ∧ (3 * 429 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_430 (_ : ¬ (3 * 430 + 2).Prime) (_ : ¬ (3 * 430 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 430 ∧ (6 * k + 7).Prime ∧ (3 * 430 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_431 (_ : ¬ (3 * 431 + 2).Prime) (_ : ¬ (3 * 431 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 431 ∧ (6 * k + 7).Prime ∧ (3 * 431 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_432 (_ : ¬ (3 * 432 + 2).Prime) (h2 : ¬ (3 * 432 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 432 ∧ (6 * k + 7).Prime ∧ (3 * 432 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_433 (h1 : ¬ (3 * 433 + 2).Prime) (_ : ¬ (3 * 433 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 433 ∧ (6 * k + 7).Prime ∧ (3 * 433 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_434 (_ : ¬ (3 * 434 + 2).Prime) (h2 : ¬ (3 * 434 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 434 ∧ (6 * k + 7).Prime ∧ (3 * 434 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_435 (h1 : ¬ (3 * 435 + 2).Prime) (_ : ¬ (3 * 435 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 435 ∧ (6 * k + 7).Prime ∧ (3 * 435 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_436 (_ : ¬ (3 * 436 + 2).Prime) (_ : ¬ (3 * 436 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 436 ∧ (6 * k + 7).Prime ∧ (3 * 436 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_437 (_ : ¬ (3 * 437 + 2).Prime) (_ : ¬ (3 * 437 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 437 ∧ (6 * k + 7).Prime ∧ (3 * 437 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_438 (_ : ¬ (3 * 438 + 2).Prime) (h2 : ¬ (3 * 438 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 438 ∧ (6 * k + 7).Prime ∧ (3 * 438 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_439 (h1 : ¬ (3 * 439 + 2).Prime) (_ : ¬ (3 * 439 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 439 ∧ (6 * k + 7).Prime ∧ (3 * 439 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_440 (_ : ¬ (3 * 440 + 2).Prime) (_ : ¬ (3 * 440 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 440 ∧ (6 * k + 7).Prime ∧ (3 * 440 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_441 (_ : ¬ (3 * 441 + 2).Prime) (_ : ¬ (3 * 441 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 441 ∧ (6 * k + 7).Prime ∧ (3 * 441 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_442 (_ : ¬ (3 * 442 + 2).Prime) (_ : ¬ (3 * 442 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 442 ∧ (6 * k + 7).Prime ∧ (3 * 442 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_443 (_ : ¬ (3 * 443 + 2).Prime) (_ : ¬ (3 * 443 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 443 ∧ (6 * k + 7).Prime ∧ (3 * 443 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_444 (_ : ¬ (3 * 444 + 2).Prime) (_ : ¬ (3 * 444 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 444 ∧ (6 * k + 7).Prime ∧ (3 * 444 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_445 (_ : ¬ (3 * 445 + 2).Prime) (_ : ¬ (3 * 445 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 445 ∧ (6 * k + 7).Prime ∧ (3 * 445 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_446 (_ : ¬ (3 * 446 + 2).Prime) (_ : ¬ (3 * 446 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 446 ∧ (6 * k + 7).Prime ∧ (3 * 446 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_447 (_ : ¬ (3 * 447 + 2).Prime) (_ : ¬ (3 * 447 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 447 ∧ (6 * k + 7).Prime ∧ (3 * 447 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_448 (_ : ¬ (3 * 448 + 2).Prime) (_ : ¬ (3 * 448 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 448 ∧ (6 * k + 7).Prime ∧ (3 * 448 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_449 (_ : ¬ (3 * 449 + 2).Prime) (_ : ¬ (3 * 449 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 449 ∧ (6 * k + 7).Prime ∧ (3 * 449 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_450 (_ : ¬ (3 * 450 + 2).Prime) (_ : ¬ (3 * 450 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 450 ∧ (6 * k + 7).Prime ∧ (3 * 450 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_451 (_ : ¬ (3 * 451 + 2).Prime) (_ : ¬ (3 * 451 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 451 ∧ (6 * k + 7).Prime ∧ (3 * 451 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨22, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_452 (_ : ¬ (3 * 452 + 2).Prime) (h2 : ¬ (3 * 452 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 452 ∧ (6 * k + 7).Prime ∧ (3 * 452 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_453 (h1 : ¬ (3 * 453 + 2).Prime) (_ : ¬ (3 * 453 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 453 ∧ (6 * k + 7).Prime ∧ (3 * 453 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_454 (_ : ¬ (3 * 454 + 2).Prime) (h2 : ¬ (3 * 454 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 454 ∧ (6 * k + 7).Prime ∧ (3 * 454 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_455 (h1 : ¬ (3 * 455 + 2).Prime) (_ : ¬ (3 * 455 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 455 ∧ (6 * k + 7).Prime ∧ (3 * 455 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_456 (_ : ¬ (3 * 456 + 2).Prime) (h2 : ¬ (3 * 456 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 456 ∧ (6 * k + 7).Prime ∧ (3 * 456 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_457 (h1 : ¬ (3 * 457 + 2).Prime) (_ : ¬ (3 * 457 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 457 ∧ (6 * k + 7).Prime ∧ (3 * 457 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_458 (_ : ¬ (3 * 458 + 2).Prime) (_ : ¬ (3 * 458 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 458 ∧ (6 * k + 7).Prime ∧ (3 * 458 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_459 (_ : ¬ (3 * 459 + 2).Prime) (_ : ¬ (3 * 459 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 459 ∧ (6 * k + 7).Prime ∧ (3 * 459 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_460 (_ : ¬ (3 * 460 + 2).Prime) (_ : ¬ (3 * 460 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 460 ∧ (6 * k + 7).Prime ∧ (3 * 460 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_461 (_ : ¬ (3 * 461 + 2).Prime) (_ : ¬ (3 * 461 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 461 ∧ (6 * k + 7).Prime ∧ (3 * 461 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_462 (_ : ¬ (3 * 462 + 2).Prime) (_ : ¬ (3 * 462 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 462 ∧ (6 * k + 7).Prime ∧ (3 * 462 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_463 (_ : ¬ (3 * 463 + 2).Prime) (_ : ¬ (3 * 463 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 463 ∧ (6 * k + 7).Prime ∧ (3 * 463 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_464 (_ : ¬ (3 * 464 + 2).Prime) (_ : ¬ (3 * 464 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 464 ∧ (6 * k + 7).Prime ∧ (3 * 464 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_465 (_ : ¬ (3 * 465 + 2).Prime) (_ : ¬ (3 * 465 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 465 ∧ (6 * k + 7).Prime ∧ (3 * 465 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_466 (_ : ¬ (3 * 466 + 2).Prime) (_ : ¬ (3 * 466 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 466 ∧ (6 * k + 7).Prime ∧ (3 * 466 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_467 (_ : ¬ (3 * 467 + 2).Prime) (_ : ¬ (3 * 467 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 467 ∧ (6 * k + 7).Prime ∧ (3 * 467 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_468 (_ : ¬ (3 * 468 + 2).Prime) (h2 : ¬ (3 * 468 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 468 ∧ (6 * k + 7).Prime ∧ (3 * 468 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_469 (h1 : ¬ (3 * 469 + 2).Prime) (_ : ¬ (3 * 469 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 469 ∧ (6 * k + 7).Prime ∧ (3 * 469 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_470 (_ : ¬ (3 * 470 + 2).Prime) (_ : ¬ (3 * 470 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 470 ∧ (6 * k + 7).Prime ∧ (3 * 470 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_471 (_ : ¬ (3 * 471 + 2).Prime) (_ : ¬ (3 * 471 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 471 ∧ (6 * k + 7).Prime ∧ (3 * 471 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_472 (_ : ¬ (3 * 472 + 2).Prime) (_ : ¬ (3 * 472 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 472 ∧ (6 * k + 7).Prime ∧ (3 * 472 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_473 (_ : ¬ (3 * 473 + 2).Prime) (_ : ¬ (3 * 473 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 473 ∧ (6 * k + 7).Prime ∧ (3 * 473 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_474 (_ : ¬ (3 * 474 + 2).Prime) (h2 : ¬ (3 * 474 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 474 ∧ (6 * k + 7).Prime ∧ (3 * 474 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_475 (h1 : ¬ (3 * 475 + 2).Prime) (_ : ¬ (3 * 475 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 475 ∧ (6 * k + 7).Prime ∧ (3 * 475 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_476 (_ : ¬ (3 * 476 + 2).Prime) (h2 : ¬ (3 * 476 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 476 ∧ (6 * k + 7).Prime ∧ (3 * 476 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_477 (h1 : ¬ (3 * 477 + 2).Prime) (_ : ¬ (3 * 477 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 477 ∧ (6 * k + 7).Prime ∧ (3 * 477 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_478 (_ : ¬ (3 * 478 + 2).Prime) (h2 : ¬ (3 * 478 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 478 ∧ (6 * k + 7).Prime ∧ (3 * 478 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_479 (h1 : ¬ (3 * 479 + 2).Prime) (_ : ¬ (3 * 479 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 479 ∧ (6 * k + 7).Prime ∧ (3 * 479 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h1
private theorem exists_480 (_ : ¬ (3 * 480 + 2).Prime) (_ : ¬ (3 * 480 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 480 ∧ (6 * k + 7).Prime ∧ (3 * 480 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_481 (_ : ¬ (3 * 481 + 2).Prime) (_ : ¬ (3 * 481 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 481 ∧ (6 * k + 7).Prime ∧ (3 * 481 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_482 (_ : ¬ (3 * 482 + 2).Prime) (h2 : ¬ (3 * 482 + 5).Prime) : ∃ k : ℕ, 0 < k ∧ 2 * k < 482 ∧ (6 * k + 7).Prime ∧ (3 * 482 + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime :=
  absurd (by norm_num) h2
private theorem exists_block_333_352 (m : ℕ) (hlo : 333 ≤ m) (hhi : m ≤ 352) (h1 : ¬ (3 * m + 2).Prime) (h2 : ¬ (3 * m + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 7).Prime ∧ (3 * m + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime := by
  interval_cases m
  · exact exists_333 h1 h2
  · exact exists_334 h1 h2
  · exact exists_335 h1 h2
  · exact exists_336 h1 h2
  · exact exists_337 h1 h2
  · exact exists_338 h1 h2
  · exact exists_339 h1 h2
  · exact exists_340 h1 h2
  · exact exists_341 h1 h2
  · exact exists_342 h1 h2
  · exact exists_343 h1 h2
  · exact exists_344 h1 h2
  · exact exists_345 h1 h2
  · exact exists_346 h1 h2
  · exact exists_347 h1 h2
  · exact exists_348 h1 h2
  · exact exists_349 h1 h2
  · exact exists_350 h1 h2
  · exact exists_351 h1 h2
  · exact exists_352 h1 h2
private theorem exists_block_353_372 (m : ℕ) (hlo : 353 ≤ m) (hhi : m ≤ 372) (h1 : ¬ (3 * m + 2).Prime) (h2 : ¬ (3 * m + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 7).Prime ∧ (3 * m + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime := by
  interval_cases m
  · exact exists_353 h1 h2
  · exact exists_354 h1 h2
  · exact exists_355 h1 h2
  · exact exists_356 h1 h2
  · exact exists_357 h1 h2
  · exact exists_358 h1 h2
  · exact exists_359 h1 h2
  · exact exists_360 h1 h2
  · exact exists_361 h1 h2
  · exact exists_362 h1 h2
  · exact exists_363 h1 h2
  · exact exists_364 h1 h2
  · exact exists_365 h1 h2
  · exact exists_366 h1 h2
  · exact exists_367 h1 h2
  · exact exists_368 h1 h2
  · exact exists_369 h1 h2
  · exact exists_370 h1 h2
  · exact exists_371 h1 h2
  · exact exists_372 h1 h2
private theorem exists_block_373_392 (m : ℕ) (hlo : 373 ≤ m) (hhi : m ≤ 392) (h1 : ¬ (3 * m + 2).Prime) (h2 : ¬ (3 * m + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 7).Prime ∧ (3 * m + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime := by
  interval_cases m
  · exact exists_373 h1 h2
  · exact exists_374 h1 h2
  · exact exists_375 h1 h2
  · exact exists_376 h1 h2
  · exact exists_377 h1 h2
  · exact exists_378 h1 h2
  · exact exists_379 h1 h2
  · exact exists_380 h1 h2
  · exact exists_381 h1 h2
  · exact exists_382 h1 h2
  · exact exists_383 h1 h2
  · exact exists_384 h1 h2
  · exact exists_385 h1 h2
  · exact exists_386 h1 h2
  · exact exists_387 h1 h2
  · exact exists_388 h1 h2
  · exact exists_389 h1 h2
  · exact exists_390 h1 h2
  · exact exists_391 h1 h2
  · exact exists_392 h1 h2
private theorem exists_block_393_412 (m : ℕ) (hlo : 393 ≤ m) (hhi : m ≤ 412) (h1 : ¬ (3 * m + 2).Prime) (h2 : ¬ (3 * m + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 7).Prime ∧ (3 * m + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime := by
  interval_cases m
  · exact exists_393 h1 h2
  · exact exists_394 h1 h2
  · exact exists_395 h1 h2
  · exact exists_396 h1 h2
  · exact exists_397 h1 h2
  · exact exists_398 h1 h2
  · exact exists_399 h1 h2
  · exact exists_400 h1 h2
  · exact exists_401 h1 h2
  · exact exists_402 h1 h2
  · exact exists_403 h1 h2
  · exact exists_404 h1 h2
  · exact exists_405 h1 h2
  · exact exists_406 h1 h2
  · exact exists_407 h1 h2
  · exact exists_408 h1 h2
  · exact exists_409 h1 h2
  · exact exists_410 h1 h2
  · exact exists_411 h1 h2
  · exact exists_412 h1 h2
private theorem exists_block_413_432 (m : ℕ) (hlo : 413 ≤ m) (hhi : m ≤ 432) (h1 : ¬ (3 * m + 2).Prime) (h2 : ¬ (3 * m + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 7).Prime ∧ (3 * m + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime := by
  interval_cases m
  · exact exists_413 h1 h2
  · exact exists_414 h1 h2
  · exact exists_415 h1 h2
  · exact exists_416 h1 h2
  · exact exists_417 h1 h2
  · exact exists_418 h1 h2
  · exact exists_419 h1 h2
  · exact exists_420 h1 h2
  · exact exists_421 h1 h2
  · exact exists_422 h1 h2
  · exact exists_423 h1 h2
  · exact exists_424 h1 h2
  · exact exists_425 h1 h2
  · exact exists_426 h1 h2
  · exact exists_427 h1 h2
  · exact exists_428 h1 h2
  · exact exists_429 h1 h2
  · exact exists_430 h1 h2
  · exact exists_431 h1 h2
  · exact exists_432 h1 h2
private theorem exists_block_433_452 (m : ℕ) (hlo : 433 ≤ m) (hhi : m ≤ 452) (h1 : ¬ (3 * m + 2).Prime) (h2 : ¬ (3 * m + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 7).Prime ∧ (3 * m + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime := by
  interval_cases m
  · exact exists_433 h1 h2
  · exact exists_434 h1 h2
  · exact exists_435 h1 h2
  · exact exists_436 h1 h2
  · exact exists_437 h1 h2
  · exact exists_438 h1 h2
  · exact exists_439 h1 h2
  · exact exists_440 h1 h2
  · exact exists_441 h1 h2
  · exact exists_442 h1 h2
  · exact exists_443 h1 h2
  · exact exists_444 h1 h2
  · exact exists_445 h1 h2
  · exact exists_446 h1 h2
  · exact exists_447 h1 h2
  · exact exists_448 h1 h2
  · exact exists_449 h1 h2
  · exact exists_450 h1 h2
  · exact exists_451 h1 h2
  · exact exists_452 h1 h2
private theorem exists_block_453_472 (m : ℕ) (hlo : 453 ≤ m) (hhi : m ≤ 472) (h1 : ¬ (3 * m + 2).Prime) (h2 : ¬ (3 * m + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 7).Prime ∧ (3 * m + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime := by
  interval_cases m
  · exact exists_453 h1 h2
  · exact exists_454 h1 h2
  · exact exists_455 h1 h2
  · exact exists_456 h1 h2
  · exact exists_457 h1 h2
  · exact exists_458 h1 h2
  · exact exists_459 h1 h2
  · exact exists_460 h1 h2
  · exact exists_461 h1 h2
  · exact exists_462 h1 h2
  · exact exists_463 h1 h2
  · exact exists_464 h1 h2
  · exact exists_465 h1 h2
  · exact exists_466 h1 h2
  · exact exists_467 h1 h2
  · exact exists_468 h1 h2
  · exact exists_469 h1 h2
  · exact exists_470 h1 h2
  · exact exists_471 h1 h2
  · exact exists_472 h1 h2
private theorem exists_block_473_482 (m : ℕ) (hlo : 473 ≤ m) (hhi : m ≤ 482) (h1 : ¬ (3 * m + 2).Prime) (h2 : ¬ (3 * m + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 7).Prime ∧ (3 * m + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime := by
  interval_cases m
  · exact exists_473 h1 h2
  · exact exists_474 h1 h2
  · exact exists_475 h1 h2
  · exact exists_476 h1 h2
  · exact exists_477 h1 h2
  · exact exists_478 h1 h2
  · exact exists_479 h1 h2
  · exact exists_480 h1 h2
  · exact exists_481 h1 h2
  · exact exists_482 h1 h2

private theorem exists_of_range (m : ℕ) (hn : 332 < m) (hN : m ≤ 482) (h1 : ¬ (3 * m + 2).Prime) (h2 : ¬ (3 * m + 5).Prime) :
    ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 7).Prime ∧ (3 * m + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime := by
  rcases Nat.lt_or_ge m 353 with h353 | h353
  · exact exists_block_333_352 m (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h353) h1 h2
  rcases Nat.lt_or_ge m 373 with h373 | h373
  · exact exists_block_353_372 m h353 (Nat.lt_succ_iff.mp h373) h1 h2
  rcases Nat.lt_or_ge m 393 with h393 | h393
  · exact exists_block_373_392 m h373 (Nat.lt_succ_iff.mp h393) h1 h2
  rcases Nat.lt_or_ge m 413 with h413 | h413
  · exact exists_block_393_412 m h393 (Nat.lt_succ_iff.mp h413) h1 h2
  rcases Nat.lt_or_ge m 433 with h433 | h433
  · exact exists_block_413_432 m h413 (Nat.lt_succ_iff.mp h433) h1 h2
  rcases Nat.lt_or_ge m 453 with h453 | h453
  · exact exists_block_433_452 m h433 (Nat.lt_succ_iff.mp h453) h1 h2
  rcases Nat.lt_or_ge m 473 with h473 | h473
  · exact exists_block_453_472 m h453 (Nat.lt_succ_iff.mp h473) h1 h2
  exact exists_block_473_482 m h473 hN h1 h2

def H1 : Prop :=
  ∀ m : ℕ, 1000 < 3 * m + 2 → m ≤ 482 → ¬ (3 * m + 2).Prime → ¬ (3 * m + 5).Prime → ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 7).Prime ∧ (3 * m + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime

def H2 : Prop :=
  ∀ m : ℕ, 482 < m → ¬ (3 * m + 2).Prime → ¬ (3 * m + 5).Prime → ∃ k : ℕ, 0 < k ∧ 2 * k < m ∧ (6 * k + 7).Prime ∧ (3 * m + 2 + (3 * ((k + 1) * (3 * k + 2) / 2))).Prime

theorem H1_holds : H1 := by
  intro m hm hN h1 h2
  exact exists_of_range m (by omega) hN h1 h2

theorem main : H1 → H2 → OMA.R_oeis_a232109_R1_H2_R1.H3 := by
  intro h1 h2 m hm hn1 hn2
  rcases Nat.lt_or_ge 482 m with h | h
  · exact h2 m h hn1 hn2
  · exact h1 m hm h hn1 hn2

end OMA.R_oeis_a232109_R1_H2_R1_H3_R1
