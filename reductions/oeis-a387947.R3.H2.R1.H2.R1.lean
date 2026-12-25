import OMAReductions.R_oeis_a387947_R3_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a387947.R3.H2.R1 at m = 500 (cases in [351, 500]). -/

namespace OMA.R_oeis_a387947_R3_H2_R1_H2_R1

private theorem exists_351 (ho : Odd 351) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 351 ∧ 351 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 351 ∧ 351 ∣ a * (2 * b + a) :=
  ⟨6, 114, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_352 (ho : Odd 352) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 352 ∧ 352 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 352 ∧ 352 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_353 (ho : Odd 353) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 353 ∧ 353 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 353 ∧ 353 ∣ a * (2 * b + a) :=
  ⟨5, 174, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_354 (ho : Odd 354) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 354 ∧ 354 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 354 ∧ 354 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_355 (ho : Odd 355) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 355 ∧ 355 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 355 ∧ 355 ∣ a * (2 * b + a) :=
  ⟨3, 176, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_356 (ho : Odd 356) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 356 ∧ 356 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 356 ∧ 356 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_357 (ho : Odd 357) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 357 ∧ 357 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 357 ∧ 357 ∣ a * (2 * b + a) :=
  ⟨3, 296, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_358 (ho : Odd 358) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 358 ∧ 358 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 358 ∧ 358 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_359 (ho : Odd 359) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 359 ∧ 359 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 359 ∧ 359 ∣ a * (2 * b + a) :=
  ⟨7, 176, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_360 (ho : Odd 360) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 360 ∧ 360 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 360 ∧ 360 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_361 (ho : Odd 361) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 361 ∧ 361 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 361 ∧ 361 ∣ a * (2 * b + a) :=
  ⟨19, 95, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_362 (ho : Odd 362) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 362 ∧ 362 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 362 ∧ 362 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_363 (ho : Odd 363) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 363 ∧ 363 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 363 ∧ 363 ∣ a * (2 * b + a) :=
  ⟨6, 239, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_364 (ho : Odd 364) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 364 ∧ 364 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 364 ∧ 364 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_365 (ho : Odd 365) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 365 ∧ 365 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 365 ∧ 365 ∣ a * (2 * b + a) :=
  ⟨7, 179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_366 (ho : Odd 366) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 366 ∧ 366 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 366 ∧ 366 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_367 (ho : Odd 367) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 367 ∧ 367 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 367 ∧ 367 ∣ a * (2 * b + a) :=
  ⟨15, 176, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_368 (ho : Odd 368) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 368 ∧ 368 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 368 ∧ 368 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_369 (ho : Odd 369) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 369 ∧ 369 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 369 ∧ 369 ∣ a * (2 * b + a) :=
  ⟨3, 183, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_370 (ho : Odd 370) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 370 ∧ 370 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 370 ∧ 370 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_371 (ho : Odd 371) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 371 ∧ 371 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 371 ∧ 371 ∣ a * (2 * b + a) :=
  ⟨7, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_372 (ho : Odd 372) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 372 ∧ 372 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 372 ∧ 372 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_373 (ho : Odd 373) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 373 ∧ 373 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 373 ∧ 373 ∣ a * (2 * b + a) :=
  ⟨15, 179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_374 (ho : Odd 374) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 374 ∧ 374 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 374 ∧ 374 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_375 (ho : Odd 375) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 375 ∧ 375 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 375 ∧ 375 ∣ a * (2 * b + a) :=
  ⟨3, 186, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_376 (ho : Odd 376) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 376 ∧ 376 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 376 ∧ 376 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_377 (ho : Odd 377) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 377 ∧ 377 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 377 ∧ 377 ∣ a * (2 * b + a) :=
  ⟨5, 186, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_378 (ho : Odd 378) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 378 ∧ 378 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 378 ∧ 378 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_379 (ho : Odd 379) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 379 ∧ 379 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 379 ∧ 379 ∣ a * (2 * b + a) :=
  ⟨21, 179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_380 (ho : Odd 380) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 380 ∧ 380 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 380 ∧ 380 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_381 (ho : Odd 381) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 381 ∧ 381 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 381 ∧ 381 ∣ a * (2 * b + a) :=
  ⟨15, 183, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_382 (ho : Odd 382) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 382 ∧ 382 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 382 ∧ 382 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_383 (ho : Odd 383) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 383 ∧ 383 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 383 ∧ 383 ∣ a * (2 * b + a) :=
  ⟨5, 189, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_384 (ho : Odd 384) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 384 ∧ 384 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 384 ∧ 384 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_385 (ho : Odd 385) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 385 ∧ 385 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 385 ∧ 385 ∣ a * (2 * b + a) :=
  ⟨3, 191, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_386 (ho : Odd 386) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 386 ∧ 386 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 386 ∧ 386 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_387 (ho : Odd 387) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 387 ∧ 387 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 387 ∧ 387 ∣ a * (2 * b + a) :=
  ⟨9, 146, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_388 (ho : Odd 388) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 388 ∧ 388 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 388 ∧ 388 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_389 (ho : Odd 389) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 389 ∧ 389 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 389 ∧ 389 ∣ a * (2 * b + a) :=
  ⟨7, 191, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_390 (ho : Odd 390) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 390 ∧ 390 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 390 ∧ 390 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_391 (ho : Odd 391) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 391 ∧ 391 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 391 ∧ 391 ∣ a * (2 * b + a) :=
  ⟨9, 191, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_392 (ho : Odd 392) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 392 ∧ 392 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 392 ∧ 392 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_393 (ho : Odd 393) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 393 ∧ 393 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 393 ∧ 393 ∣ a * (2 * b + a) :=
  ⟨3, 326, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_394 (ho : Odd 394) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 394 ∧ 394 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 394 ∧ 394 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_395 (ho : Odd 395) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 395 ∧ 395 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 395 ∧ 395 ∣ a * (2 * b + a) :=
  ⟨13, 191, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_396 (ho : Odd 396) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 396 ∧ 396 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 396 ∧ 396 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_397 (ho : Odd 397) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 397 ∧ 397 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 397 ∧ 397 ∣ a * (2 * b + a) :=
  ⟨45, 176, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_398 (ho : Odd 398) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 398 ∧ 398 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 398 ∧ 398 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_399 (ho : Odd 399) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 399 ∧ 399 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 399 ∧ 399 ∣ a * (2 * b + a) :=
  ⟨3, 65, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_400 (ho : Odd 400) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 400 ∧ 400 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 400 ∧ 400 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_401 (ho : Odd 401) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 401 ∧ 401 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 401 ∧ 401 ∣ a * (2 * b + a) :=
  ⟨19, 191, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_402 (ho : Odd 402) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 402 ∧ 402 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 402 ∧ 402 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_403 (ho : Odd 403) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 403 ∧ 403 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 403 ∧ 403 ∣ a * (2 * b + a) :=
  ⟨13, 350, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_404 (ho : Odd 404) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 404 ∧ 404 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 404 ∧ 404 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_405 (ho : Odd 405) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 405 ∧ 405 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 405 ∧ 405 ∣ a * (2 * b + a) :=
  ⟨15, 6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_406 (ho : Odd 406) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 406 ∧ 406 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 406 ∧ 406 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_407 (ho : Odd 407) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 407 ∧ 407 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 407 ∧ 407 ∣ a * (2 * b + a) :=
  ⟨11, 198, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_408 (ho : Odd 408) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 408 ∧ 408 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 408 ∧ 408 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_409 (ho : Odd 409) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 409 ∧ 409 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 409 ∧ 409 ∣ a * (2 * b + a) :=
  ⟨9, 200, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_410 (ho : Odd 410) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 410 ∧ 410 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 410 ∧ 410 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_411 (ho : Odd 411) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 411 ∧ 411 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 411 ∧ 411 ∣ a * (2 * b + a) :=
  ⟨6, 134, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_412 (ho : Odd 412) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 412 ∧ 412 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 412 ∧ 412 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_413 (ho : Odd 413) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 413 ∧ 413 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 413 ∧ 413 ∣ a * (2 * b + a) :=
  ⟨5, 204, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_414 (ho : Odd 414) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 414 ∧ 414 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 414 ∧ 414 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_415 (ho : Odd 415) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 415 ∧ 415 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 415 ∧ 415 ∣ a * (2 * b + a) :=
  ⟨5, 39, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_416 (ho : Odd 416) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 416 ∧ 416 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 416 ∧ 416 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_417 (ho : Odd 417) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 417 ∧ 417 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 417 ∧ 417 ∣ a * (2 * b + a) :=
  ⟨9, 65, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_418 (ho : Odd 418) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 418 ∧ 418 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 418 ∧ 418 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_419 (ho : Odd 419) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 419 ∧ 419 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 419 ∧ 419 ∣ a * (2 * b + a) :=
  ⟨1, 209, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_420 (ho : Odd 420) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 420 ∧ 420 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 420 ∧ 420 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_421 (ho : Odd 421) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 421 ∧ 421 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 421 ∧ 421 ∣ a * (2 * b + a) :=
  ⟨21, 200, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_422 (ho : Odd 422) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 422 ∧ 422 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 422 ∧ 422 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_423 (ho : Odd 423) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 423 ∧ 423 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 423 ∧ 423 ∣ a * (2 * b + a) :=
  ⟨15, 63, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_424 (ho : Odd 424) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 424 ∧ 424 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 424 ∧ 424 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_425 (ho : Odd 425) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 425 ∧ 425 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 425 ∧ 425 ∣ a * (2 * b + a) :=
  ⟨5, 210, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_426 (ho : Odd 426) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 426 ∧ 426 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 426 ∧ 426 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_427 (ho : Odd 427) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 427 ∧ 427 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 427 ∧ 427 ∣ a * (2 * b + a) :=
  ⟨14, 54, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_428 (ho : Odd 428) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 428 ∧ 428 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 428 ∧ 428 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_429 (ho : Odd 429) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 429 ∧ 429 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 429 ∧ 429 ∣ a * (2 * b + a) :=
  ⟨6, 140, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_430 (ho : Odd 430) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 430 ∧ 430 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 430 ∧ 430 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_431 (ho : Odd 431) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 431 ∧ 431 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 431 ∧ 431 ∣ a * (2 * b + a) :=
  ⟨1, 215, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_432 (ho : Odd 432) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 432 ∧ 432 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 432 ∧ 432 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_433 (ho : Odd 433) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 433 ∧ 433 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 433 ∧ 433 ∣ a * (2 * b + a) :=
  ⟨15, 209, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_434 (ho : Odd 434) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 434 ∧ 434 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 434 ∧ 434 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_435 (ho : Odd 435) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 435 ∧ 435 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 435 ∧ 435 ∣ a * (2 * b + a) :=
  ⟨3, 216, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_436 (ho : Odd 436) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 436 ∧ 436 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 436 ∧ 436 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_437 (ho : Odd 437) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 437 ∧ 437 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 437 ∧ 437 ∣ a * (2 * b + a) :=
  ⟨5, 216, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_438 (ho : Odd 438) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 438 ∧ 438 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 438 ∧ 438 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_439 (ho : Odd 439) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 439 ∧ 439 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 439 ∧ 439 ∣ a * (2 * b + a) :=
  ⟨9, 215, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_440 (ho : Odd 440) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 440 ∧ 440 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 440 ∧ 440 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_441 (ho : Odd 441) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 441 ∧ 441 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 441 ∧ 441 ∣ a * (2 * b + a) :=
  ⟨3, 366, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_442 (ho : Odd 442) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 442 ∧ 442 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 442 ∧ 442 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_443 (ho : Odd 443) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 443 ∧ 443 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 443 ∧ 443 ∣ a * (2 * b + a) :=
  ⟨5, 219, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_444 (ho : Odd 444) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 444 ∧ 444 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 444 ∧ 444 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_445 (ho : Odd 445) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 445 ∧ 445 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 445 ∧ 445 ∣ a * (2 * b + a) :=
  ⟨3, 221, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_446 (ho : Odd 446) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 446 ∧ 446 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 446 ∧ 446 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_447 (ho : Odd 447) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 447 ∧ 447 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 447 ∧ 447 ∣ a * (2 * b + a) :=
  ⟨9, 219, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_448 (ho : Odd 448) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 448 ∧ 448 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 448 ∧ 448 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_449 (ho : Odd 449) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 449 ∧ 449 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 449 ∧ 449 ∣ a * (2 * b + a) :=
  ⟨7, 221, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_450 (ho : Odd 450) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 450 ∧ 450 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 450 ∧ 450 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_451 (ho : Odd 451) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 451 ∧ 451 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 451 ∧ 451 ∣ a * (2 * b + a) :=
  ⟨9, 221, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_452 (ho : Odd 452) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 452 ∧ 452 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 452 ∧ 452 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_453 (ho : Odd 453) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 453 ∧ 453 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 453 ∧ 453 ∣ a * (2 * b + a) :=
  ⟨12, 296, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_454 (ho : Odd 454) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 454 ∧ 454 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 454 ∧ 454 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_455 (ho : Odd 455) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 455 ∧ 455 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 455 ∧ 455 ∣ a * (2 * b + a) :=
  ⟨7, 29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_456 (ho : Odd 456) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 456 ∧ 456 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 456 ∧ 456 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_457 (ho : Odd 457) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 457 ∧ 457 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 457 ∧ 457 ∣ a * (2 * b + a) :=
  ⟨9, 224, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_458 (ho : Odd 458) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 458 ∧ 458 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 458 ∧ 458 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_459 (ho : Odd 459) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 459 ∧ 459 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 459 ∧ 459 ∣ a * (2 * b + a) :=
  ⟨3, 75, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_460 (ho : Odd 460) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 460 ∧ 460 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 460 ∧ 460 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_461 (ho : Odd 461) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 461 ∧ 461 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 461 ∧ 461 ∣ a * (2 * b + a) :=
  ⟨1, 230, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_462 (ho : Odd 462) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 462 ∧ 462 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 462 ∧ 462 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_463 (ho : Odd 463) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 463 ∧ 463 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 463 ∧ 463 ∣ a * (2 * b + a) :=
  ⟨3, 230, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_464 (ho : Odd 464) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 464 ∧ 464 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 464 ∧ 464 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_465 (ho : Odd 465) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 465 ∧ 465 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 465 ∧ 465 ∣ a * (2 * b + a) :=
  ⟨15, 8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_466 (ho : Odd 466) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 466 ∧ 466 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 466 ∧ 466 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_467 (ho : Odd 467) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 467 ∧ 467 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 467 ∧ 467 ∣ a * (2 * b + a) :=
  ⟨11, 228, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_468 (ho : Odd 468) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 468 ∧ 468 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 468 ∧ 468 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_469 (ho : Odd 469) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 469 ∧ 469 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 469 ∧ 469 ∣ a * (2 * b + a) :=
  ⟨9, 230, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_470 (ho : Odd 470) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 470 ∧ 470 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 470 ∧ 470 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_471 (ho : Odd 471) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 471 ∧ 471 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 471 ∧ 471 ∣ a * (2 * b + a) :=
  ⟨9, 74, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_472 (ho : Odd 472) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 472 ∧ 472 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 472 ∧ 472 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_473 (ho : Odd 473) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 473 ∧ 473 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 473 ∧ 473 ∣ a * (2 * b + a) :=
  ⟨13, 230, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_474 (ho : Odd 474) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 474 ∧ 474 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 474 ∧ 474 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_475 (ho : Odd 475) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 475 ∧ 475 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 475 ∧ 475 ∣ a * (2 * b + a) :=
  ⟨15, 230, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_476 (ho : Odd 476) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 476 ∧ 476 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 476 ∧ 476 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_477 (ho : Odd 477) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 477 ∧ 477 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 477 ∧ 477 ∣ a * (2 * b + a) :=
  ⟨3, 78, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_478 (ho : Odd 478) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 478 ∧ 478 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 478 ∧ 478 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_479 (ho : Odd 479) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 479 ∧ 479 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 479 ∧ 479 ∣ a * (2 * b + a) :=
  ⟨19, 230, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_480 (ho : Odd 480) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 480 ∧ 480 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 480 ∧ 480 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_481 (ho : Odd 481) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 481 ∧ 481 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 481 ∧ 481 ∣ a * (2 * b + a) :=
  ⟨13, 86, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_482 (ho : Odd 482) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 482 ∧ 482 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 482 ∧ 482 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_483 (ho : Odd 483) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 483 ∧ 483 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 483 ∧ 483 ∣ a * (2 * b + a) :=
  ⟨21, 300, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_484 (ho : Odd 484) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 484 ∧ 484 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 484 ∧ 484 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_485 (ho : Odd 485) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 485 ∧ 485 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 485 ∧ 485 ∣ a * (2 * b + a) :=
  ⟨15, 41, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_486 (ho : Odd 486) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 486 ∧ 486 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 486 ∧ 486 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_487 (ho : Odd 487) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 487 ∧ 487 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 487 ∧ 487 ∣ a * (2 * b + a) :=
  ⟨21, 233, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_488 (ho : Odd 488) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 488 ∧ 488 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 488 ∧ 488 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_489 (ho : Odd 489) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 489 ∧ 489 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 489 ∧ 489 ∣ a * (2 * b + a) :=
  ⟨6, 323, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_490 (ho : Odd 490) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 490 ∧ 490 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 490 ∧ 490 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_491 (ho : Odd 491) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 491 ∧ 491 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 491 ∧ 491 ∣ a * (2 * b + a) :=
  ⟨29, 231, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_492 (ho : Odd 492) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 492 ∧ 492 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 492 ∧ 492 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_493 (ho : Odd 493) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 493 ∧ 493 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 493 ∧ 493 ∣ a * (2 * b + a) :=
  ⟨15, 239, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_494 (ho : Odd 494) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 494 ∧ 494 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 494 ∧ 494 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_495 (ho : Odd 495) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 495 ∧ 495 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 495 ∧ 495 ∣ a * (2 * b + a) :=
  ⟨3, 411, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_496 (ho : Odd 496) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 496 ∧ 496 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 496 ∧ 496 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_497 (ho : Odd 497) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 497 ∧ 497 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 497 ∧ 497 ∣ a * (2 * b + a) :=
  ⟨11, 243, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_498 (ho : Odd 498) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 498 ∧ 498 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 498 ∧ 498 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega
private theorem exists_499 (ho : Odd 499) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 499 ∧ 499 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 499 ∧ 499 ∣ a * (2 * b + a) :=
  ⟨9, 245, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_500 (ho : Odd 500) (hp : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 500 ∧ 500 ∣ p * (p - 2))) : ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * 500 ∧ 500 ∣ a * (2 * b + a) :=
  by rcases ho with ⟨k, hk⟩; omega

private theorem block_351_375 (m : ℕ) (hlo : 351 ≤ m) (hhi : m ≤ 375) (h0 : Odd m) (h1 : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ m ∧ m ∣ p * (p - 2))) :
    ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * m ∧ m ∣ a * (2 * b + a) := by
  interval_cases m
  · exact exists_351 h0 h1
  · exact exists_352 h0 h1
  · exact exists_353 h0 h1
  · exact exists_354 h0 h1
  · exact exists_355 h0 h1
  · exact exists_356 h0 h1
  · exact exists_357 h0 h1
  · exact exists_358 h0 h1
  · exact exists_359 h0 h1
  · exact exists_360 h0 h1
  · exact exists_361 h0 h1
  · exact exists_362 h0 h1
  · exact exists_363 h0 h1
  · exact exists_364 h0 h1
  · exact exists_365 h0 h1
  · exact exists_366 h0 h1
  · exact exists_367 h0 h1
  · exact exists_368 h0 h1
  · exact exists_369 h0 h1
  · exact exists_370 h0 h1
  · exact exists_371 h0 h1
  · exact exists_372 h0 h1
  · exact exists_373 h0 h1
  · exact exists_374 h0 h1
  · exact exists_375 h0 h1
private theorem block_376_400 (m : ℕ) (hlo : 376 ≤ m) (hhi : m ≤ 400) (h0 : Odd m) (h1 : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ m ∧ m ∣ p * (p - 2))) :
    ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * m ∧ m ∣ a * (2 * b + a) := by
  interval_cases m
  · exact exists_376 h0 h1
  · exact exists_377 h0 h1
  · exact exists_378 h0 h1
  · exact exists_379 h0 h1
  · exact exists_380 h0 h1
  · exact exists_381 h0 h1
  · exact exists_382 h0 h1
  · exact exists_383 h0 h1
  · exact exists_384 h0 h1
  · exact exists_385 h0 h1
  · exact exists_386 h0 h1
  · exact exists_387 h0 h1
  · exact exists_388 h0 h1
  · exact exists_389 h0 h1
  · exact exists_390 h0 h1
  · exact exists_391 h0 h1
  · exact exists_392 h0 h1
  · exact exists_393 h0 h1
  · exact exists_394 h0 h1
  · exact exists_395 h0 h1
  · exact exists_396 h0 h1
  · exact exists_397 h0 h1
  · exact exists_398 h0 h1
  · exact exists_399 h0 h1
  · exact exists_400 h0 h1
private theorem block_401_425 (m : ℕ) (hlo : 401 ≤ m) (hhi : m ≤ 425) (h0 : Odd m) (h1 : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ m ∧ m ∣ p * (p - 2))) :
    ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * m ∧ m ∣ a * (2 * b + a) := by
  interval_cases m
  · exact exists_401 h0 h1
  · exact exists_402 h0 h1
  · exact exists_403 h0 h1
  · exact exists_404 h0 h1
  · exact exists_405 h0 h1
  · exact exists_406 h0 h1
  · exact exists_407 h0 h1
  · exact exists_408 h0 h1
  · exact exists_409 h0 h1
  · exact exists_410 h0 h1
  · exact exists_411 h0 h1
  · exact exists_412 h0 h1
  · exact exists_413 h0 h1
  · exact exists_414 h0 h1
  · exact exists_415 h0 h1
  · exact exists_416 h0 h1
  · exact exists_417 h0 h1
  · exact exists_418 h0 h1
  · exact exists_419 h0 h1
  · exact exists_420 h0 h1
  · exact exists_421 h0 h1
  · exact exists_422 h0 h1
  · exact exists_423 h0 h1
  · exact exists_424 h0 h1
  · exact exists_425 h0 h1
private theorem block_426_450 (m : ℕ) (hlo : 426 ≤ m) (hhi : m ≤ 450) (h0 : Odd m) (h1 : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ m ∧ m ∣ p * (p - 2))) :
    ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * m ∧ m ∣ a * (2 * b + a) := by
  interval_cases m
  · exact exists_426 h0 h1
  · exact exists_427 h0 h1
  · exact exists_428 h0 h1
  · exact exists_429 h0 h1
  · exact exists_430 h0 h1
  · exact exists_431 h0 h1
  · exact exists_432 h0 h1
  · exact exists_433 h0 h1
  · exact exists_434 h0 h1
  · exact exists_435 h0 h1
  · exact exists_436 h0 h1
  · exact exists_437 h0 h1
  · exact exists_438 h0 h1
  · exact exists_439 h0 h1
  · exact exists_440 h0 h1
  · exact exists_441 h0 h1
  · exact exists_442 h0 h1
  · exact exists_443 h0 h1
  · exact exists_444 h0 h1
  · exact exists_445 h0 h1
  · exact exists_446 h0 h1
  · exact exists_447 h0 h1
  · exact exists_448 h0 h1
  · exact exists_449 h0 h1
  · exact exists_450 h0 h1
private theorem block_451_475 (m : ℕ) (hlo : 451 ≤ m) (hhi : m ≤ 475) (h0 : Odd m) (h1 : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ m ∧ m ∣ p * (p - 2))) :
    ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * m ∧ m ∣ a * (2 * b + a) := by
  interval_cases m
  · exact exists_451 h0 h1
  · exact exists_452 h0 h1
  · exact exists_453 h0 h1
  · exact exists_454 h0 h1
  · exact exists_455 h0 h1
  · exact exists_456 h0 h1
  · exact exists_457 h0 h1
  · exact exists_458 h0 h1
  · exact exists_459 h0 h1
  · exact exists_460 h0 h1
  · exact exists_461 h0 h1
  · exact exists_462 h0 h1
  · exact exists_463 h0 h1
  · exact exists_464 h0 h1
  · exact exists_465 h0 h1
  · exact exists_466 h0 h1
  · exact exists_467 h0 h1
  · exact exists_468 h0 h1
  · exact exists_469 h0 h1
  · exact exists_470 h0 h1
  · exact exists_471 h0 h1
  · exact exists_472 h0 h1
  · exact exists_473 h0 h1
  · exact exists_474 h0 h1
  · exact exists_475 h0 h1
private theorem block_476_500 (m : ℕ) (hlo : 476 ≤ m) (hhi : m ≤ 500) (h0 : Odd m) (h1 : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ m ∧ m ∣ p * (p - 2))) :
    ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * m ∧ m ∣ a * (2 * b + a) := by
  interval_cases m
  · exact exists_476 h0 h1
  · exact exists_477 h0 h1
  · exact exists_478 h0 h1
  · exact exists_479 h0 h1
  · exact exists_480 h0 h1
  · exact exists_481 h0 h1
  · exact exists_482 h0 h1
  · exact exists_483 h0 h1
  · exact exists_484 h0 h1
  · exact exists_485 h0 h1
  · exact exists_486 h0 h1
  · exact exists_487 h0 h1
  · exact exists_488 h0 h1
  · exact exists_489 h0 h1
  · exact exists_490 h0 h1
  · exact exists_491 h0 h1
  · exact exists_492 h0 h1
  · exact exists_493 h0 h1
  · exact exists_494 h0 h1
  · exact exists_495 h0 h1
  · exact exists_496 h0 h1
  · exact exists_497 h0 h1
  · exact exists_498 h0 h1
  · exact exists_499 h0 h1
  · exact exists_500 h0 h1

private theorem of_range (m : ℕ) (hlo : 351 ≤ m) (hN : m ≤ 500) (h0 : Odd m) (h1 : (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ m ∧ m ∣ p * (p - 2))) :
    ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * m ∧ m ∣ a * (2 * b + a) := by
  rcases Nat.lt_or_ge m 376 with h376 | h376
  · exact block_351_375 m hlo (Nat.lt_succ_iff.mp h376) h0 h1
  rcases Nat.lt_or_ge m 401 with h401 | h401
  · exact block_376_400 m h376 (Nat.lt_succ_iff.mp h401) h0 h1
  rcases Nat.lt_or_ge m 426 with h426 | h426
  · exact block_401_425 m h401 (Nat.lt_succ_iff.mp h426) h0 h1
  rcases Nat.lt_or_ge m 451 with h451 | h451
  · exact block_426_450 m h426 (Nat.lt_succ_iff.mp h451) h0 h1
  rcases Nat.lt_or_ge m 476 with h476 | h476
  · exact block_451_475 m h451 (Nat.lt_succ_iff.mp h476) h0 h1
  exact block_476_500 m h476 hN h0 h1

def H1 : Prop := ∀ m : ℕ, 350 < m → m ≤ 500 → Odd m → (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ m ∧ m ∣ p * (p - 2)) → ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * m ∧ m ∣ a * (2 * b + a)

def H2 : Prop := ∀ m : ℕ, 500 < m → Odd m → (∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ m ∧ m ∣ p * (p - 2)) → ∃ a b : ℕ, 0 < a ∧ (2 * b + 1).Prime ∧ (2 * (b + a) + 1).Prime ∧ 2 * (b + a) + 1 ≤ 2 * m ∧ m ∣ a * (2 * b + a)

theorem H1_holds : H1 := by
  intro m hlo hhi h0 h1
  have hl : 351 ≤ m := by omega
  exact of_range m hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a387947_R3_H2_R1.H2 := by
  intro h1 h2 m hlo a0 a1
  by_cases hle : m ≤ 500
  · exact h1 m hlo hle a0 a1
  · exact h2 m (by omega) a0 a1

end OMA.R_oeis_a387947_R3_H2_R1_H2_R1
