import OMAReductions.R_oeis_a083338_R1_H2_R1_H1_R1
import Mathlib

/-! Threshold split for H2 of oeis-a083338.R1.H2.R1.H1.R1 at n = 450 (cases in [301, 450]). -/

namespace OMA.R_oeis_a083338_R1_H2_R1_H1_R1_H2_R1

private theorem exists_301 (hm : 301 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 301 :=
  ⟨3, 5, 293, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_302 (hm : 302 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 302 :=
  by omega
private theorem exists_303 (hm : 303 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 303 :=
  by omega
private theorem exists_304 (hm : 304 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 304 :=
  by omega
private theorem exists_305 (hm : 305 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 305 :=
  ⟨3, 19, 283, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_306 (hm : 306 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 306 :=
  by omega
private theorem exists_307 (hm : 307 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 307 :=
  by omega
private theorem exists_308 (hm : 308 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 308 :=
  by omega
private theorem exists_309 (hm : 309 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 309 :=
  ⟨3, 13, 293, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_310 (hm : 310 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 310 :=
  by omega
private theorem exists_311 (hm : 311 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 311 :=
  by omega
private theorem exists_312 (hm : 312 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 312 :=
  by omega
private theorem exists_313 (hm : 313 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 313 :=
  ⟨3, 3, 307, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_314 (hm : 314 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 314 :=
  by omega
private theorem exists_315 (hm : 315 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 315 :=
  by omega
private theorem exists_316 (hm : 316 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 316 :=
  by omega
private theorem exists_317 (hm : 317 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 317 :=
  ⟨2, 2, 313, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_318 (hm : 318 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 318 :=
  by omega
private theorem exists_319 (hm : 319 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 319 :=
  by omega
private theorem exists_320 (hm : 320 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 320 :=
  by omega
private theorem exists_321 (hm : 321 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 321 :=
  ⟨2, 2, 317, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_322 (hm : 322 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 322 :=
  by omega
private theorem exists_323 (hm : 323 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 323 :=
  by omega
private theorem exists_324 (hm : 324 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 324 :=
  by omega
private theorem exists_325 (hm : 325 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 325 :=
  ⟨3, 5, 317, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_326 (hm : 326 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 326 :=
  by omega
private theorem exists_327 (hm : 327 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 327 :=
  by omega
private theorem exists_328 (hm : 328 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 328 :=
  by omega
private theorem exists_329 (hm : 329 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 329 :=
  ⟨3, 13, 313, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_330 (hm : 330 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 330 :=
  by omega
private theorem exists_331 (hm : 331 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 331 :=
  by omega
private theorem exists_332 (hm : 332 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 332 :=
  by omega
private theorem exists_333 (hm : 333 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 333 :=
  ⟨3, 13, 317, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_334 (hm : 334 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 334 :=
  by omega
private theorem exists_335 (hm : 335 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 335 :=
  by omega
private theorem exists_336 (hm : 336 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 336 :=
  by omega
private theorem exists_337 (hm : 337 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 337 :=
  ⟨3, 3, 331, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_338 (hm : 338 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 338 :=
  by omega
private theorem exists_339 (hm : 339 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 339 :=
  by omega
private theorem exists_340 (hm : 340 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 340 :=
  by omega
private theorem exists_341 (hm : 341 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 341 :=
  ⟨2, 2, 337, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_342 (hm : 342 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 342 :=
  by omega
private theorem exists_343 (hm : 343 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 343 :=
  by omega
private theorem exists_344 (hm : 344 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 344 :=
  by omega
private theorem exists_345 (hm : 345 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 345 :=
  ⟨3, 5, 337, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_346 (hm : 346 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 346 :=
  by omega
private theorem exists_347 (hm : 347 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 347 :=
  by omega
private theorem exists_348 (hm : 348 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 348 :=
  by omega
private theorem exists_349 (hm : 349 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 349 :=
  ⟨3, 29, 317, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_350 (hm : 350 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 350 :=
  by omega
private theorem exists_351 (hm : 351 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 351 :=
  by omega
private theorem exists_352 (hm : 352 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 352 :=
  by omega
private theorem exists_353 (hm : 353 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 353 :=
  ⟨2, 2, 349, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_354 (hm : 354 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 354 :=
  by omega
private theorem exists_355 (hm : 355 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 355 :=
  by omega
private theorem exists_356 (hm : 356 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 356 :=
  by omega
private theorem exists_357 (hm : 357 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 357 :=
  ⟨2, 2, 353, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_358 (hm : 358 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 358 :=
  by omega
private theorem exists_359 (hm : 359 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 359 :=
  by omega
private theorem exists_360 (hm : 360 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 360 :=
  by omega
private theorem exists_361 (hm : 361 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 361 :=
  ⟨3, 5, 353, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_362 (hm : 362 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 362 :=
  by omega
private theorem exists_363 (hm : 363 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 363 :=
  by omega
private theorem exists_364 (hm : 364 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 364 :=
  by omega
private theorem exists_365 (hm : 365 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 365 :=
  ⟨3, 3, 359, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_366 (hm : 366 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 366 :=
  by omega
private theorem exists_367 (hm : 367 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 367 :=
  by omega
private theorem exists_368 (hm : 368 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 368 :=
  by omega
private theorem exists_369 (hm : 369 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 369 :=
  ⟨3, 7, 359, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_370 (hm : 370 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 370 :=
  by omega
private theorem exists_371 (hm : 371 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 371 :=
  by omega
private theorem exists_372 (hm : 372 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 372 :=
  by omega
private theorem exists_373 (hm : 373 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 373 :=
  ⟨3, 3, 367, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_374 (hm : 374 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 374 :=
  by omega
private theorem exists_375 (hm : 375 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 375 :=
  by omega
private theorem exists_376 (hm : 376 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 376 :=
  by omega
private theorem exists_377 (hm : 377 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 377 :=
  ⟨2, 2, 373, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_378 (hm : 378 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 378 :=
  by omega
private theorem exists_379 (hm : 379 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 379 :=
  by omega
private theorem exists_380 (hm : 380 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 380 :=
  by omega
private theorem exists_381 (hm : 381 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 381 :=
  ⟨3, 5, 373, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_382 (hm : 382 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 382 :=
  by omega
private theorem exists_383 (hm : 383 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 383 :=
  by omega
private theorem exists_384 (hm : 384 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 384 :=
  by omega
private theorem exists_385 (hm : 385 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 385 :=
  ⟨3, 3, 379, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_386 (hm : 386 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 386 :=
  by omega
private theorem exists_387 (hm : 387 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 387 :=
  by omega
private theorem exists_388 (hm : 388 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 388 :=
  by omega
private theorem exists_389 (hm : 389 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 389 :=
  ⟨3, 3, 383, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_390 (hm : 390 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 390 :=
  by omega
private theorem exists_391 (hm : 391 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 391 :=
  by omega
private theorem exists_392 (hm : 392 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 392 :=
  by omega
private theorem exists_393 (hm : 393 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 393 :=
  ⟨2, 2, 389, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_394 (hm : 394 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 394 :=
  by omega
private theorem exists_395 (hm : 395 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 395 :=
  by omega
private theorem exists_396 (hm : 396 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 396 :=
  by omega
private theorem exists_397 (hm : 397 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 397 :=
  ⟨3, 5, 389, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_398 (hm : 398 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 398 :=
  by omega
private theorem exists_399 (hm : 399 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 399 :=
  by omega
private theorem exists_400 (hm : 400 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 400 :=
  by omega
private theorem exists_401 (hm : 401 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 401 :=
  ⟨2, 2, 397, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_402 (hm : 402 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 402 :=
  by omega
private theorem exists_403 (hm : 403 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 403 :=
  by omega
private theorem exists_404 (hm : 404 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 404 :=
  by omega
private theorem exists_405 (hm : 405 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 405 :=
  ⟨2, 2, 401, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_406 (hm : 406 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 406 :=
  by omega
private theorem exists_407 (hm : 407 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 407 :=
  by omega
private theorem exists_408 (hm : 408 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 408 :=
  by omega
private theorem exists_409 (hm : 409 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 409 :=
  ⟨3, 5, 401, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_410 (hm : 410 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 410 :=
  by omega
private theorem exists_411 (hm : 411 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 411 :=
  by omega
private theorem exists_412 (hm : 412 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 412 :=
  by omega
private theorem exists_413 (hm : 413 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 413 :=
  ⟨2, 2, 409, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_414 (hm : 414 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 414 :=
  by omega
private theorem exists_415 (hm : 415 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 415 :=
  by omega
private theorem exists_416 (hm : 416 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 416 :=
  by omega
private theorem exists_417 (hm : 417 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 417 :=
  ⟨3, 5, 409, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_418 (hm : 418 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 418 :=
  by omega
private theorem exists_419 (hm : 419 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 419 :=
  by omega
private theorem exists_420 (hm : 420 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 420 :=
  by omega
private theorem exists_421 (hm : 421 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 421 :=
  ⟨3, 17, 401, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_422 (hm : 422 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 422 :=
  by omega
private theorem exists_423 (hm : 423 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 423 :=
  by omega
private theorem exists_424 (hm : 424 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 424 :=
  by omega
private theorem exists_425 (hm : 425 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 425 :=
  ⟨2, 2, 421, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_426 (hm : 426 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 426 :=
  by omega
private theorem exists_427 (hm : 427 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 427 :=
  by omega
private theorem exists_428 (hm : 428 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 428 :=
  by omega
private theorem exists_429 (hm : 429 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 429 :=
  ⟨3, 5, 421, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_430 (hm : 430 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 430 :=
  by omega
private theorem exists_431 (hm : 431 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 431 :=
  by omega
private theorem exists_432 (hm : 432 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 432 :=
  by omega
private theorem exists_433 (hm : 433 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 433 :=
  ⟨3, 11, 419, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_434 (hm : 434 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 434 :=
  by omega
private theorem exists_435 (hm : 435 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 435 :=
  by omega
private theorem exists_436 (hm : 436 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 436 :=
  by omega
private theorem exists_437 (hm : 437 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 437 :=
  ⟨2, 2, 433, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_438 (hm : 438 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 438 :=
  by omega
private theorem exists_439 (hm : 439 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 439 :=
  by omega
private theorem exists_440 (hm : 440 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 440 :=
  by omega
private theorem exists_441 (hm : 441 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 441 :=
  ⟨3, 5, 433, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_442 (hm : 442 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 442 :=
  by omega
private theorem exists_443 (hm : 443 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 443 :=
  by omega
private theorem exists_444 (hm : 444 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 444 :=
  by omega
private theorem exists_445 (hm : 445 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 445 :=
  ⟨3, 3, 439, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_446 (hm : 446 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 446 :=
  by omega
private theorem exists_447 (hm : 447 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 447 :=
  by omega
private theorem exists_448 (hm : 448 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 448 :=
  by omega
private theorem exists_449 (hm : 449 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 449 :=
  ⟨3, 3, 443, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_450 (hm : 450 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 450 :=
  by omega

private theorem block_301_325 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 325) (h0 : Odd n) (h1 : n % 4 = 1) :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n := by
  interval_cases n
  · exact exists_301 h1
  · exact exists_302 h1
  · exact exists_303 h1
  · exact exists_304 h1
  · exact exists_305 h1
  · exact exists_306 h1
  · exact exists_307 h1
  · exact exists_308 h1
  · exact exists_309 h1
  · exact exists_310 h1
  · exact exists_311 h1
  · exact exists_312 h1
  · exact exists_313 h1
  · exact exists_314 h1
  · exact exists_315 h1
  · exact exists_316 h1
  · exact exists_317 h1
  · exact exists_318 h1
  · exact exists_319 h1
  · exact exists_320 h1
  · exact exists_321 h1
  · exact exists_322 h1
  · exact exists_323 h1
  · exact exists_324 h1
  · exact exists_325 h1
private theorem block_326_350 (n : ℕ) (hlo : 326 ≤ n) (hhi : n ≤ 350) (h0 : Odd n) (h1 : n % 4 = 1) :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n := by
  interval_cases n
  · exact exists_326 h1
  · exact exists_327 h1
  · exact exists_328 h1
  · exact exists_329 h1
  · exact exists_330 h1
  · exact exists_331 h1
  · exact exists_332 h1
  · exact exists_333 h1
  · exact exists_334 h1
  · exact exists_335 h1
  · exact exists_336 h1
  · exact exists_337 h1
  · exact exists_338 h1
  · exact exists_339 h1
  · exact exists_340 h1
  · exact exists_341 h1
  · exact exists_342 h1
  · exact exists_343 h1
  · exact exists_344 h1
  · exact exists_345 h1
  · exact exists_346 h1
  · exact exists_347 h1
  · exact exists_348 h1
  · exact exists_349 h1
  · exact exists_350 h1
private theorem block_351_375 (n : ℕ) (hlo : 351 ≤ n) (hhi : n ≤ 375) (h0 : Odd n) (h1 : n % 4 = 1) :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n := by
  interval_cases n
  · exact exists_351 h1
  · exact exists_352 h1
  · exact exists_353 h1
  · exact exists_354 h1
  · exact exists_355 h1
  · exact exists_356 h1
  · exact exists_357 h1
  · exact exists_358 h1
  · exact exists_359 h1
  · exact exists_360 h1
  · exact exists_361 h1
  · exact exists_362 h1
  · exact exists_363 h1
  · exact exists_364 h1
  · exact exists_365 h1
  · exact exists_366 h1
  · exact exists_367 h1
  · exact exists_368 h1
  · exact exists_369 h1
  · exact exists_370 h1
  · exact exists_371 h1
  · exact exists_372 h1
  · exact exists_373 h1
  · exact exists_374 h1
  · exact exists_375 h1
private theorem block_376_400 (n : ℕ) (hlo : 376 ≤ n) (hhi : n ≤ 400) (h0 : Odd n) (h1 : n % 4 = 1) :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n := by
  interval_cases n
  · exact exists_376 h1
  · exact exists_377 h1
  · exact exists_378 h1
  · exact exists_379 h1
  · exact exists_380 h1
  · exact exists_381 h1
  · exact exists_382 h1
  · exact exists_383 h1
  · exact exists_384 h1
  · exact exists_385 h1
  · exact exists_386 h1
  · exact exists_387 h1
  · exact exists_388 h1
  · exact exists_389 h1
  · exact exists_390 h1
  · exact exists_391 h1
  · exact exists_392 h1
  · exact exists_393 h1
  · exact exists_394 h1
  · exact exists_395 h1
  · exact exists_396 h1
  · exact exists_397 h1
  · exact exists_398 h1
  · exact exists_399 h1
  · exact exists_400 h1
private theorem block_401_425 (n : ℕ) (hlo : 401 ≤ n) (hhi : n ≤ 425) (h0 : Odd n) (h1 : n % 4 = 1) :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n := by
  interval_cases n
  · exact exists_401 h1
  · exact exists_402 h1
  · exact exists_403 h1
  · exact exists_404 h1
  · exact exists_405 h1
  · exact exists_406 h1
  · exact exists_407 h1
  · exact exists_408 h1
  · exact exists_409 h1
  · exact exists_410 h1
  · exact exists_411 h1
  · exact exists_412 h1
  · exact exists_413 h1
  · exact exists_414 h1
  · exact exists_415 h1
  · exact exists_416 h1
  · exact exists_417 h1
  · exact exists_418 h1
  · exact exists_419 h1
  · exact exists_420 h1
  · exact exists_421 h1
  · exact exists_422 h1
  · exact exists_423 h1
  · exact exists_424 h1
  · exact exists_425 h1
private theorem block_426_450 (n : ℕ) (hlo : 426 ≤ n) (hhi : n ≤ 450) (h0 : Odd n) (h1 : n % 4 = 1) :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n := by
  interval_cases n
  · exact exists_426 h1
  · exact exists_427 h1
  · exact exists_428 h1
  · exact exists_429 h1
  · exact exists_430 h1
  · exact exists_431 h1
  · exact exists_432 h1
  · exact exists_433 h1
  · exact exists_434 h1
  · exact exists_435 h1
  · exact exists_436 h1
  · exact exists_437 h1
  · exact exists_438 h1
  · exact exists_439 h1
  · exact exists_440 h1
  · exact exists_441 h1
  · exact exists_442 h1
  · exact exists_443 h1
  · exact exists_444 h1
  · exact exists_445 h1
  · exact exists_446 h1
  · exact exists_447 h1
  · exact exists_448 h1
  · exact exists_449 h1
  · exact exists_450 h1

private theorem of_range (n : ℕ) (hlo : 301 ≤ n) (hN : n ≤ 450) (h0 : Odd n) (h1 : n % 4 = 1) :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n := by
  rcases Nat.lt_or_ge n 326 with h326 | h326
  · exact block_301_325 n hlo (Nat.lt_succ_iff.mp h326) h0 h1
  rcases Nat.lt_or_ge n 351 with h351 | h351
  · exact block_326_350 n h326 (Nat.lt_succ_iff.mp h351) h0 h1
  rcases Nat.lt_or_ge n 376 with h376 | h376
  · exact block_351_375 n h351 (Nat.lt_succ_iff.mp h376) h0 h1
  rcases Nat.lt_or_ge n 401 with h401 | h401
  · exact block_376_400 n h376 (Nat.lt_succ_iff.mp h401) h0 h1
  rcases Nat.lt_or_ge n 426 with h426 | h426
  · exact block_401_425 n h401 (Nat.lt_succ_iff.mp h426) h0 h1
  exact block_426_450 n h426 hN h0 h1

def H1 : Prop := ∀ n : ℕ, 300 < n → n ≤ 450 → Odd n → n % 4 = 1 → ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n

def H2 : Prop := ∀ n : ℕ, 450 < n → Odd n → n % 4 = 1 → ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1
  have hl : 301 ≤ n := by omega
  exact of_range n hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a083338_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 n a0 hlo a1
  by_cases hle : n ≤ 450
  · exact h1 n hlo hle a0 a1
  · exact h2 n (by omega) a0 a1

end OMA.R_oeis_a083338_R1_H2_R1_H1_R1_H2_R1
