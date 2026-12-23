import OMAReductions.R_oeis_a002620_R2
import Mathlib

/-
  Every m with 300 ≤ m ≤ 449 has a prime strictly between m*m and m*m + m.
  The leftover is every m > 449.
-/

namespace OMA.R_oeis_a002620_R2_H1_R1

private theorem exists_300 : ∃ p : ℕ, p.Prime ∧ 300 * 300 < p ∧ p < 300 * 300 + 300 :=
  ⟨90001, by norm_num, by norm_num, by norm_num⟩
private theorem exists_301 : ∃ p : ℕ, p.Prime ∧ 301 * 301 < p ∧ p < 301 * 301 + 301 :=
  ⟨90617, by norm_num, by norm_num, by norm_num⟩
private theorem exists_302 : ∃ p : ℕ, p.Prime ∧ 302 * 302 < p ∧ p < 302 * 302 + 302 :=
  ⟨91229, by norm_num, by norm_num, by norm_num⟩
private theorem exists_303 : ∃ p : ℕ, p.Prime ∧ 303 * 303 < p ∧ p < 303 * 303 + 303 :=
  ⟨91811, by norm_num, by norm_num, by norm_num⟩
private theorem exists_304 : ∃ p : ℕ, p.Prime ∧ 304 * 304 < p ∧ p < 304 * 304 + 304 :=
  ⟨92419, by norm_num, by norm_num, by norm_num⟩
private theorem exists_305 : ∃ p : ℕ, p.Prime ∧ 305 * 305 < p ∧ p < 305 * 305 + 305 :=
  ⟨93047, by norm_num, by norm_num, by norm_num⟩
private theorem exists_306 : ∃ p : ℕ, p.Prime ∧ 306 * 306 < p ∧ p < 306 * 306 + 306 :=
  ⟨93637, by norm_num, by norm_num, by norm_num⟩
private theorem exists_307 : ∃ p : ℕ, p.Prime ∧ 307 * 307 < p ∧ p < 307 * 307 + 307 :=
  ⟨94253, by norm_num, by norm_num, by norm_num⟩
private theorem exists_308 : ∃ p : ℕ, p.Prime ∧ 308 * 308 < p ∧ p < 308 * 308 + 308 :=
  ⟨94873, by norm_num, by norm_num, by norm_num⟩
private theorem exists_309 : ∃ p : ℕ, p.Prime ∧ 309 * 309 < p ∧ p < 309 * 309 + 309 :=
  ⟨95483, by norm_num, by norm_num, by norm_num⟩
private theorem exists_310 : ∃ p : ℕ, p.Prime ∧ 310 * 310 < p ∧ p < 310 * 310 + 310 :=
  ⟨96137, by norm_num, by norm_num, by norm_num⟩
private theorem exists_311 : ∃ p : ℕ, p.Prime ∧ 311 * 311 < p ∧ p < 311 * 311 + 311 :=
  ⟨96731, by norm_num, by norm_num, by norm_num⟩
private theorem exists_312 : ∃ p : ℕ, p.Prime ∧ 312 * 312 < p ∧ p < 312 * 312 + 312 :=
  ⟨97367, by norm_num, by norm_num, by norm_num⟩
private theorem exists_313 : ∃ p : ℕ, p.Prime ∧ 313 * 313 < p ∧ p < 313 * 313 + 313 :=
  ⟨97973, by norm_num, by norm_num, by norm_num⟩
private theorem exists_314 : ∃ p : ℕ, p.Prime ∧ 314 * 314 < p ∧ p < 314 * 314 + 314 :=
  ⟨98597, by norm_num, by norm_num, by norm_num⟩
private theorem exists_315 : ∃ p : ℕ, p.Prime ∧ 315 * 315 < p ∧ p < 315 * 315 + 315 :=
  ⟨99233, by norm_num, by norm_num, by norm_num⟩
private theorem exists_316 : ∃ p : ℕ, p.Prime ∧ 316 * 316 < p ∧ p < 316 * 316 + 316 :=
  ⟨99859, by norm_num, by norm_num, by norm_num⟩
private theorem exists_317 : ∃ p : ℕ, p.Prime ∧ 317 * 317 < p ∧ p < 317 * 317 + 317 :=
  ⟨100493, by norm_num, by norm_num, by norm_num⟩
private theorem exists_318 : ∃ p : ℕ, p.Prime ∧ 318 * 318 < p ∧ p < 318 * 318 + 318 :=
  ⟨101141, by norm_num, by norm_num, by norm_num⟩
private theorem exists_319 : ∃ p : ℕ, p.Prime ∧ 319 * 319 < p ∧ p < 319 * 319 + 319 :=
  ⟨101771, by norm_num, by norm_num, by norm_num⟩
private theorem exists_320 : ∃ p : ℕ, p.Prime ∧ 320 * 320 < p ∧ p < 320 * 320 + 320 :=
  ⟨102407, by norm_num, by norm_num, by norm_num⟩
private theorem exists_321 : ∃ p : ℕ, p.Prime ∧ 321 * 321 < p ∧ p < 321 * 321 + 321 :=
  ⟨103043, by norm_num, by norm_num, by norm_num⟩
private theorem exists_322 : ∃ p : ℕ, p.Prime ∧ 322 * 322 < p ∧ p < 322 * 322 + 322 :=
  ⟨103687, by norm_num, by norm_num, by norm_num⟩
private theorem exists_323 : ∃ p : ℕ, p.Prime ∧ 323 * 323 < p ∧ p < 323 * 323 + 323 :=
  ⟨104347, by norm_num, by norm_num, by norm_num⟩
private theorem exists_324 : ∃ p : ℕ, p.Prime ∧ 324 * 324 < p ∧ p < 324 * 324 + 324 :=
  ⟨104987, by norm_num, by norm_num, by norm_num⟩
private theorem exists_325 : ∃ p : ℕ, p.Prime ∧ 325 * 325 < p ∧ p < 325 * 325 + 325 :=
  ⟨105649, by norm_num, by norm_num, by norm_num⟩
private theorem exists_326 : ∃ p : ℕ, p.Prime ∧ 326 * 326 < p ∧ p < 326 * 326 + 326 :=
  ⟨106277, by norm_num, by norm_num, by norm_num⟩
private theorem exists_327 : ∃ p : ℕ, p.Prime ∧ 327 * 327 < p ∧ p < 327 * 327 + 327 :=
  ⟨106937, by norm_num, by norm_num, by norm_num⟩
private theorem exists_328 : ∃ p : ℕ, p.Prime ∧ 328 * 328 < p ∧ p < 328 * 328 + 328 :=
  ⟨107599, by norm_num, by norm_num, by norm_num⟩
private theorem exists_329 : ∃ p : ℕ, p.Prime ∧ 329 * 329 < p ∧ p < 329 * 329 + 329 :=
  ⟨108247, by norm_num, by norm_num, by norm_num⟩
private theorem exists_330 : ∃ p : ℕ, p.Prime ∧ 330 * 330 < p ∧ p < 330 * 330 + 330 :=
  ⟨108907, by norm_num, by norm_num, by norm_num⟩
private theorem exists_331 : ∃ p : ℕ, p.Prime ∧ 331 * 331 < p ∧ p < 331 * 331 + 331 :=
  ⟨109567, by norm_num, by norm_num, by norm_num⟩
private theorem exists_332 : ∃ p : ℕ, p.Prime ∧ 332 * 332 < p ∧ p < 332 * 332 + 332 :=
  ⟨110233, by norm_num, by norm_num, by norm_num⟩
private theorem exists_333 : ∃ p : ℕ, p.Prime ∧ 333 * 333 < p ∧ p < 333 * 333 + 333 :=
  ⟨110899, by norm_num, by norm_num, by norm_num⟩
private theorem exists_334 : ∃ p : ℕ, p.Prime ∧ 334 * 334 < p ∧ p < 334 * 334 + 334 :=
  ⟨111577, by norm_num, by norm_num, by norm_num⟩
private theorem exists_335 : ∃ p : ℕ, p.Prime ∧ 335 * 335 < p ∧ p < 335 * 335 + 335 :=
  ⟨112237, by norm_num, by norm_num, by norm_num⟩
private theorem exists_336 : ∃ p : ℕ, p.Prime ∧ 336 * 336 < p ∧ p < 336 * 336 + 336 :=
  ⟨112901, by norm_num, by norm_num, by norm_num⟩
private theorem exists_337 : ∃ p : ℕ, p.Prime ∧ 337 * 337 < p ∧ p < 337 * 337 + 337 :=
  ⟨113591, by norm_num, by norm_num, by norm_num⟩
private theorem exists_338 : ∃ p : ℕ, p.Prime ∧ 338 * 338 < p ∧ p < 338 * 338 + 338 :=
  ⟨114259, by norm_num, by norm_num, by norm_num⟩
private theorem exists_339 : ∃ p : ℕ, p.Prime ∧ 339 * 339 < p ∧ p < 339 * 339 + 339 :=
  ⟨114941, by norm_num, by norm_num, by norm_num⟩
private theorem exists_340 : ∃ p : ℕ, p.Prime ∧ 340 * 340 < p ∧ p < 340 * 340 + 340 :=
  ⟨115601, by norm_num, by norm_num, by norm_num⟩
private theorem exists_341 : ∃ p : ℕ, p.Prime ∧ 341 * 341 < p ∧ p < 341 * 341 + 341 :=
  ⟨116293, by norm_num, by norm_num, by norm_num⟩
private theorem exists_342 : ∃ p : ℕ, p.Prime ∧ 342 * 342 < p ∧ p < 342 * 342 + 342 :=
  ⟨116969, by norm_num, by norm_num, by norm_num⟩
private theorem exists_343 : ∃ p : ℕ, p.Prime ∧ 343 * 343 < p ∧ p < 343 * 343 + 343 :=
  ⟨117659, by norm_num, by norm_num, by norm_num⟩
private theorem exists_344 : ∃ p : ℕ, p.Prime ∧ 344 * 344 < p ∧ p < 344 * 344 + 344 :=
  ⟨118343, by norm_num, by norm_num, by norm_num⟩
private theorem exists_345 : ∃ p : ℕ, p.Prime ∧ 345 * 345 < p ∧ p < 345 * 345 + 345 :=
  ⟨119027, by norm_num, by norm_num, by norm_num⟩
private theorem exists_346 : ∃ p : ℕ, p.Prime ∧ 346 * 346 < p ∧ p < 346 * 346 + 346 :=
  ⟨119723, by norm_num, by norm_num, by norm_num⟩
private theorem exists_347 : ∃ p : ℕ, p.Prime ∧ 347 * 347 < p ∧ p < 347 * 347 + 347 :=
  ⟨120413, by norm_num, by norm_num, by norm_num⟩
private theorem exists_348 : ∃ p : ℕ, p.Prime ∧ 348 * 348 < p ∧ p < 348 * 348 + 348 :=
  ⟨121123, by norm_num, by norm_num, by norm_num⟩
private theorem exists_349 : ∃ p : ℕ, p.Prime ∧ 349 * 349 < p ∧ p < 349 * 349 + 349 :=
  ⟨121843, by norm_num, by norm_num, by norm_num⟩
private theorem exists_350 : ∃ p : ℕ, p.Prime ∧ 350 * 350 < p ∧ p < 350 * 350 + 350 :=
  ⟨122501, by norm_num, by norm_num, by norm_num⟩
private theorem exists_351 : ∃ p : ℕ, p.Prime ∧ 351 * 351 < p ∧ p < 351 * 351 + 351 :=
  ⟨123203, by norm_num, by norm_num, by norm_num⟩
private theorem exists_352 : ∃ p : ℕ, p.Prime ∧ 352 * 352 < p ∧ p < 352 * 352 + 352 :=
  ⟨123911, by norm_num, by norm_num, by norm_num⟩
private theorem exists_353 : ∃ p : ℕ, p.Prime ∧ 353 * 353 < p ∧ p < 353 * 353 + 353 :=
  ⟨124633, by norm_num, by norm_num, by norm_num⟩
private theorem exists_354 : ∃ p : ℕ, p.Prime ∧ 354 * 354 < p ∧ p < 354 * 354 + 354 :=
  ⟨125329, by norm_num, by norm_num, by norm_num⟩
private theorem exists_355 : ∃ p : ℕ, p.Prime ∧ 355 * 355 < p ∧ p < 355 * 355 + 355 :=
  ⟨126031, by norm_num, by norm_num, by norm_num⟩
private theorem exists_356 : ∃ p : ℕ, p.Prime ∧ 356 * 356 < p ∧ p < 356 * 356 + 356 :=
  ⟨126739, by norm_num, by norm_num, by norm_num⟩
private theorem exists_357 : ∃ p : ℕ, p.Prime ∧ 357 * 357 < p ∧ p < 357 * 357 + 357 :=
  ⟨127453, by norm_num, by norm_num, by norm_num⟩
private theorem exists_358 : ∃ p : ℕ, p.Prime ∧ 358 * 358 < p ∧ p < 358 * 358 + 358 :=
  ⟨128173, by norm_num, by norm_num, by norm_num⟩
private theorem exists_359 : ∃ p : ℕ, p.Prime ∧ 359 * 359 < p ∧ p < 359 * 359 + 359 :=
  ⟨128903, by norm_num, by norm_num, by norm_num⟩
private theorem exists_360 : ∃ p : ℕ, p.Prime ∧ 360 * 360 < p ∧ p < 360 * 360 + 360 :=
  ⟨129607, by norm_num, by norm_num, by norm_num⟩
private theorem exists_361 : ∃ p : ℕ, p.Prime ∧ 361 * 361 < p ∧ p < 361 * 361 + 361 :=
  ⟨130337, by norm_num, by norm_num, by norm_num⟩
private theorem exists_362 : ∃ p : ℕ, p.Prime ∧ 362 * 362 < p ∧ p < 362 * 362 + 362 :=
  ⟨131059, by norm_num, by norm_num, by norm_num⟩
private theorem exists_363 : ∃ p : ℕ, p.Prime ∧ 363 * 363 < p ∧ p < 363 * 363 + 363 :=
  ⟨131771, by norm_num, by norm_num, by norm_num⟩
private theorem exists_364 : ∃ p : ℕ, p.Prime ∧ 364 * 364 < p ∧ p < 364 * 364 + 364 :=
  ⟨132499, by norm_num, by norm_num, by norm_num⟩
private theorem exists_365 : ∃ p : ℕ, p.Prime ∧ 365 * 365 < p ∧ p < 365 * 365 + 365 :=
  ⟨133241, by norm_num, by norm_num, by norm_num⟩
private theorem exists_366 : ∃ p : ℕ, p.Prime ∧ 366 * 366 < p ∧ p < 366 * 366 + 366 :=
  ⟨133963, by norm_num, by norm_num, by norm_num⟩
private theorem exists_367 : ∃ p : ℕ, p.Prime ∧ 367 * 367 < p ∧ p < 367 * 367 + 367 :=
  ⟨134699, by norm_num, by norm_num, by norm_num⟩
private theorem exists_368 : ∃ p : ℕ, p.Prime ∧ 368 * 368 < p ∧ p < 368 * 368 + 368 :=
  ⟨135427, by norm_num, by norm_num, by norm_num⟩
private theorem exists_369 : ∃ p : ℕ, p.Prime ∧ 369 * 369 < p ∧ p < 369 * 369 + 369 :=
  ⟨136163, by norm_num, by norm_num, by norm_num⟩
private theorem exists_370 : ∃ p : ℕ, p.Prime ∧ 370 * 370 < p ∧ p < 370 * 370 + 370 :=
  ⟨136943, by norm_num, by norm_num, by norm_num⟩
private theorem exists_371 : ∃ p : ℕ, p.Prime ∧ 371 * 371 < p ∧ p < 371 * 371 + 371 :=
  ⟨137653, by norm_num, by norm_num, by norm_num⟩
private theorem exists_372 : ∃ p : ℕ, p.Prime ∧ 372 * 372 < p ∧ p < 372 * 372 + 372 :=
  ⟨138389, by norm_num, by norm_num, by norm_num⟩
private theorem exists_373 : ∃ p : ℕ, p.Prime ∧ 373 * 373 < p ∧ p < 373 * 373 + 373 :=
  ⟨139133, by norm_num, by norm_num, by norm_num⟩
private theorem exists_374 : ∃ p : ℕ, p.Prime ∧ 374 * 374 < p ∧ p < 374 * 374 + 374 :=
  ⟨139883, by norm_num, by norm_num, by norm_num⟩
private theorem exists_375 : ∃ p : ℕ, p.Prime ∧ 375 * 375 < p ∧ p < 375 * 375 + 375 :=
  ⟨140627, by norm_num, by norm_num, by norm_num⟩
private theorem exists_376 : ∃ p : ℕ, p.Prime ∧ 376 * 376 < p ∧ p < 376 * 376 + 376 :=
  ⟨141397, by norm_num, by norm_num, by norm_num⟩
private theorem exists_377 : ∃ p : ℕ, p.Prime ∧ 377 * 377 < p ∧ p < 377 * 377 + 377 :=
  ⟨142151, by norm_num, by norm_num, by norm_num⟩
private theorem exists_378 : ∃ p : ℕ, p.Prime ∧ 378 * 378 < p ∧ p < 378 * 378 + 378 :=
  ⟨142897, by norm_num, by norm_num, by norm_num⟩
private theorem exists_379 : ∃ p : ℕ, p.Prime ∧ 379 * 379 < p ∧ p < 379 * 379 + 379 :=
  ⟨143651, by norm_num, by norm_num, by norm_num⟩
private theorem exists_380 : ∃ p : ℕ, p.Prime ∧ 380 * 380 < p ∧ p < 380 * 380 + 380 :=
  ⟨144407, by norm_num, by norm_num, by norm_num⟩
private theorem exists_381 : ∃ p : ℕ, p.Prime ∧ 381 * 381 < p ∧ p < 381 * 381 + 381 :=
  ⟨145177, by norm_num, by norm_num, by norm_num⟩
private theorem exists_382 : ∃ p : ℕ, p.Prime ∧ 382 * 382 < p ∧ p < 382 * 382 + 382 :=
  ⟨145931, by norm_num, by norm_num, by norm_num⟩
private theorem exists_383 : ∃ p : ℕ, p.Prime ∧ 383 * 383 < p ∧ p < 383 * 383 + 383 :=
  ⟨146701, by norm_num, by norm_num, by norm_num⟩
private theorem exists_384 : ∃ p : ℕ, p.Prime ∧ 384 * 384 < p ∧ p < 384 * 384 + 384 :=
  ⟨147457, by norm_num, by norm_num, by norm_num⟩
private theorem exists_385 : ∃ p : ℕ, p.Prime ∧ 385 * 385 < p ∧ p < 385 * 385 + 385 :=
  ⟨148229, by norm_num, by norm_num, by norm_num⟩
private theorem exists_386 : ∃ p : ℕ, p.Prime ∧ 386 * 386 < p ∧ p < 386 * 386 + 386 :=
  ⟨148997, by norm_num, by norm_num, by norm_num⟩
private theorem exists_387 : ∃ p : ℕ, p.Prime ∧ 387 * 387 < p ∧ p < 387 * 387 + 387 :=
  ⟨149771, by norm_num, by norm_num, by norm_num⟩
private theorem exists_388 : ∃ p : ℕ, p.Prime ∧ 388 * 388 < p ∧ p < 388 * 388 + 388 :=
  ⟨150551, by norm_num, by norm_num, by norm_num⟩
private theorem exists_389 : ∃ p : ℕ, p.Prime ∧ 389 * 389 < p ∧ p < 389 * 389 + 389 :=
  ⟨151337, by norm_num, by norm_num, by norm_num⟩
private theorem exists_390 : ∃ p : ℕ, p.Prime ∧ 390 * 390 < p ∧ p < 390 * 390 + 390 :=
  ⟨152111, by norm_num, by norm_num, by norm_num⟩
private theorem exists_391 : ∃ p : ℕ, p.Prime ∧ 391 * 391 < p ∧ p < 391 * 391 + 391 :=
  ⟨152897, by norm_num, by norm_num, by norm_num⟩
private theorem exists_392 : ∃ p : ℕ, p.Prime ∧ 392 * 392 < p ∧ p < 392 * 392 + 392 :=
  ⟨153689, by norm_num, by norm_num, by norm_num⟩
private theorem exists_393 : ∃ p : ℕ, p.Prime ∧ 393 * 393 < p ∧ p < 393 * 393 + 393 :=
  ⟨154459, by norm_num, by norm_num, by norm_num⟩
private theorem exists_394 : ∃ p : ℕ, p.Prime ∧ 394 * 394 < p ∧ p < 394 * 394 + 394 :=
  ⟨155251, by norm_num, by norm_num, by norm_num⟩
private theorem exists_395 : ∃ p : ℕ, p.Prime ∧ 395 * 395 < p ∧ p < 395 * 395 + 395 :=
  ⟨156041, by norm_num, by norm_num, by norm_num⟩
private theorem exists_396 : ∃ p : ℕ, p.Prime ∧ 396 * 396 < p ∧ p < 396 * 396 + 396 :=
  ⟨156817, by norm_num, by norm_num, by norm_num⟩
private theorem exists_397 : ∃ p : ℕ, p.Prime ∧ 397 * 397 < p ∧ p < 397 * 397 + 397 :=
  ⟨157627, by norm_num, by norm_num, by norm_num⟩
private theorem exists_398 : ∃ p : ℕ, p.Prime ∧ 398 * 398 < p ∧ p < 398 * 398 + 398 :=
  ⟨158407, by norm_num, by norm_num, by norm_num⟩
private theorem exists_399 : ∃ p : ℕ, p.Prime ∧ 399 * 399 < p ∧ p < 399 * 399 + 399 :=
  ⟨159209, by norm_num, by norm_num, by norm_num⟩
private theorem exists_400 : ∃ p : ℕ, p.Prime ∧ 400 * 400 < p ∧ p < 400 * 400 + 400 :=
  ⟨160001, by norm_num, by norm_num, by norm_num⟩
private theorem exists_401 : ∃ p : ℕ, p.Prime ∧ 401 * 401 < p ∧ p < 401 * 401 + 401 :=
  ⟨160807, by norm_num, by norm_num, by norm_num⟩
private theorem exists_402 : ∃ p : ℕ, p.Prime ∧ 402 * 402 < p ∧ p < 402 * 402 + 402 :=
  ⟨161611, by norm_num, by norm_num, by norm_num⟩
private theorem exists_403 : ∃ p : ℕ, p.Prime ∧ 403 * 403 < p ∧ p < 403 * 403 + 403 :=
  ⟨162413, by norm_num, by norm_num, by norm_num⟩
private theorem exists_404 : ∃ p : ℕ, p.Prime ∧ 404 * 404 < p ∧ p < 404 * 404 + 404 :=
  ⟨163223, by norm_num, by norm_num, by norm_num⟩
private theorem exists_405 : ∃ p : ℕ, p.Prime ∧ 405 * 405 < p ∧ p < 405 * 405 + 405 :=
  ⟨164039, by norm_num, by norm_num, by norm_num⟩
private theorem exists_406 : ∃ p : ℕ, p.Prime ∧ 406 * 406 < p ∧ p < 406 * 406 + 406 :=
  ⟨164837, by norm_num, by norm_num, by norm_num⟩
private theorem exists_407 : ∃ p : ℕ, p.Prime ∧ 407 * 407 < p ∧ p < 407 * 407 + 407 :=
  ⟨165653, by norm_num, by norm_num, by norm_num⟩
private theorem exists_408 : ∃ p : ℕ, p.Prime ∧ 408 * 408 < p ∧ p < 408 * 408 + 408 :=
  ⟨166471, by norm_num, by norm_num, by norm_num⟩
private theorem exists_409 : ∃ p : ℕ, p.Prime ∧ 409 * 409 < p ∧ p < 409 * 409 + 409 :=
  ⟨167309, by norm_num, by norm_num, by norm_num⟩
private theorem exists_410 : ∃ p : ℕ, p.Prime ∧ 410 * 410 < p ∧ p < 410 * 410 + 410 :=
  ⟨168109, by norm_num, by norm_num, by norm_num⟩
private theorem exists_411 : ∃ p : ℕ, p.Prime ∧ 411 * 411 < p ∧ p < 411 * 411 + 411 :=
  ⟨168937, by norm_num, by norm_num, by norm_num⟩
private theorem exists_412 : ∃ p : ℕ, p.Prime ∧ 412 * 412 < p ∧ p < 412 * 412 + 412 :=
  ⟨169751, by norm_num, by norm_num, by norm_num⟩
private theorem exists_413 : ∃ p : ℕ, p.Prime ∧ 413 * 413 < p ∧ p < 413 * 413 + 413 :=
  ⟨170579, by norm_num, by norm_num, by norm_num⟩
private theorem exists_414 : ∃ p : ℕ, p.Prime ∧ 414 * 414 < p ∧ p < 414 * 414 + 414 :=
  ⟨171401, by norm_num, by norm_num, by norm_num⟩
private theorem exists_415 : ∃ p : ℕ, p.Prime ∧ 415 * 415 < p ∧ p < 415 * 415 + 415 :=
  ⟨172243, by norm_num, by norm_num, by norm_num⟩
private theorem exists_416 : ∃ p : ℕ, p.Prime ∧ 416 * 416 < p ∧ p < 416 * 416 + 416 :=
  ⟨173059, by norm_num, by norm_num, by norm_num⟩
private theorem exists_417 : ∃ p : ℕ, p.Prime ∧ 417 * 417 < p ∧ p < 417 * 417 + 417 :=
  ⟨173891, by norm_num, by norm_num, by norm_num⟩
private theorem exists_418 : ∃ p : ℕ, p.Prime ∧ 418 * 418 < p ∧ p < 418 * 418 + 418 :=
  ⟨174737, by norm_num, by norm_num, by norm_num⟩
private theorem exists_419 : ∃ p : ℕ, p.Prime ∧ 419 * 419 < p ∧ p < 419 * 419 + 419 :=
  ⟨175573, by norm_num, by norm_num, by norm_num⟩
private theorem exists_420 : ∃ p : ℕ, p.Prime ∧ 420 * 420 < p ∧ p < 420 * 420 + 420 :=
  ⟨176401, by norm_num, by norm_num, by norm_num⟩
private theorem exists_421 : ∃ p : ℕ, p.Prime ∧ 421 * 421 < p ∧ p < 421 * 421 + 421 :=
  ⟨177257, by norm_num, by norm_num, by norm_num⟩
private theorem exists_422 : ∃ p : ℕ, p.Prime ∧ 422 * 422 < p ∧ p < 422 * 422 + 422 :=
  ⟨178091, by norm_num, by norm_num, by norm_num⟩
private theorem exists_423 : ∃ p : ℕ, p.Prime ∧ 423 * 423 < p ∧ p < 423 * 423 + 423 :=
  ⟨178931, by norm_num, by norm_num, by norm_num⟩
private theorem exists_424 : ∃ p : ℕ, p.Prime ∧ 424 * 424 < p ∧ p < 424 * 424 + 424 :=
  ⟨179779, by norm_num, by norm_num, by norm_num⟩
private theorem exists_425 : ∃ p : ℕ, p.Prime ∧ 425 * 425 < p ∧ p < 425 * 425 + 425 :=
  ⟨180629, by norm_num, by norm_num, by norm_num⟩
private theorem exists_426 : ∃ p : ℕ, p.Prime ∧ 426 * 426 < p ∧ p < 426 * 426 + 426 :=
  ⟨181499, by norm_num, by norm_num, by norm_num⟩
private theorem exists_427 : ∃ p : ℕ, p.Prime ∧ 427 * 427 < p ∧ p < 427 * 427 + 427 :=
  ⟨182333, by norm_num, by norm_num, by norm_num⟩
private theorem exists_428 : ∃ p : ℕ, p.Prime ∧ 428 * 428 < p ∧ p < 428 * 428 + 428 :=
  ⟨183191, by norm_num, by norm_num, by norm_num⟩
private theorem exists_429 : ∃ p : ℕ, p.Prime ∧ 429 * 429 < p ∧ p < 429 * 429 + 429 :=
  ⟨184043, by norm_num, by norm_num, by norm_num⟩
private theorem exists_430 : ∃ p : ℕ, p.Prime ∧ 430 * 430 < p ∧ p < 430 * 430 + 430 :=
  ⟨184901, by norm_num, by norm_num, by norm_num⟩
private theorem exists_431 : ∃ p : ℕ, p.Prime ∧ 431 * 431 < p ∧ p < 431 * 431 + 431 :=
  ⟨185767, by norm_num, by norm_num, by norm_num⟩
private theorem exists_432 : ∃ p : ℕ, p.Prime ∧ 432 * 432 < p ∧ p < 432 * 432 + 432 :=
  ⟨186629, by norm_num, by norm_num, by norm_num⟩
private theorem exists_433 : ∃ p : ℕ, p.Prime ∧ 433 * 433 < p ∧ p < 433 * 433 + 433 :=
  ⟨187507, by norm_num, by norm_num, by norm_num⟩
private theorem exists_434 : ∃ p : ℕ, p.Prime ∧ 434 * 434 < p ∧ p < 434 * 434 + 434 :=
  ⟨188359, by norm_num, by norm_num, by norm_num⟩
private theorem exists_435 : ∃ p : ℕ, p.Prime ∧ 435 * 435 < p ∧ p < 435 * 435 + 435 :=
  ⟨189229, by norm_num, by norm_num, by norm_num⟩
private theorem exists_436 : ∃ p : ℕ, p.Prime ∧ 436 * 436 < p ∧ p < 436 * 436 + 436 :=
  ⟨190097, by norm_num, by norm_num, by norm_num⟩
private theorem exists_437 : ∃ p : ℕ, p.Prime ∧ 437 * 437 < p ∧ p < 437 * 437 + 437 :=
  ⟨190979, by norm_num, by norm_num, by norm_num⟩
private theorem exists_438 : ∃ p : ℕ, p.Prime ∧ 438 * 438 < p ∧ p < 438 * 438 + 438 :=
  ⟨191861, by norm_num, by norm_num, by norm_num⟩
private theorem exists_439 : ∃ p : ℕ, p.Prime ∧ 439 * 439 < p ∧ p < 439 * 439 + 439 :=
  ⟨192737, by norm_num, by norm_num, by norm_num⟩
private theorem exists_440 : ∃ p : ℕ, p.Prime ∧ 440 * 440 < p ∧ p < 440 * 440 + 440 :=
  ⟨193601, by norm_num, by norm_num, by norm_num⟩
private theorem exists_441 : ∃ p : ℕ, p.Prime ∧ 441 * 441 < p ∧ p < 441 * 441 + 441 :=
  ⟨194483, by norm_num, by norm_num, by norm_num⟩
private theorem exists_442 : ∃ p : ℕ, p.Prime ∧ 442 * 442 < p ∧ p < 442 * 442 + 442 :=
  ⟨195389, by norm_num, by norm_num, by norm_num⟩
private theorem exists_443 : ∃ p : ℕ, p.Prime ∧ 443 * 443 < p ∧ p < 443 * 443 + 443 :=
  ⟨196271, by norm_num, by norm_num, by norm_num⟩
private theorem exists_444 : ∃ p : ℕ, p.Prime ∧ 444 * 444 < p ∧ p < 444 * 444 + 444 :=
  ⟨197137, by norm_num, by norm_num, by norm_num⟩
private theorem exists_445 : ∃ p : ℕ, p.Prime ∧ 445 * 445 < p ∧ p < 445 * 445 + 445 :=
  ⟨198031, by norm_num, by norm_num, by norm_num⟩
private theorem exists_446 : ∃ p : ℕ, p.Prime ∧ 446 * 446 < p ∧ p < 446 * 446 + 446 :=
  ⟨198929, by norm_num, by norm_num, by norm_num⟩
private theorem exists_447 : ∃ p : ℕ, p.Prime ∧ 447 * 447 < p ∧ p < 447 * 447 + 447 :=
  ⟨199811, by norm_num, by norm_num, by norm_num⟩
private theorem exists_448 : ∃ p : ℕ, p.Prime ∧ 448 * 448 < p ∧ p < 448 * 448 + 448 :=
  ⟨200713, by norm_num, by norm_num, by norm_num⟩
private theorem exists_449 : ∃ p : ℕ, p.Prime ∧ 449 * 449 < p ∧ p < 449 * 449 + 449 :=
  ⟨201611, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_300_319 (m : ℕ) (hlo : 300 ≤ m) (hhi : m ≤ 319) :
    ∃ p : ℕ, p.Prime ∧ m * m < p ∧ p < m * m + m := by
  interval_cases m
  · exact exists_300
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
private theorem exists_block_320_339 (m : ℕ) (hlo : 320 ≤ m) (hhi : m ≤ 339) :
    ∃ p : ℕ, p.Prime ∧ m * m < p ∧ p < m * m + m := by
  interval_cases m
  · exact exists_320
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
private theorem exists_block_340_359 (m : ℕ) (hlo : 340 ≤ m) (hhi : m ≤ 359) :
    ∃ p : ℕ, p.Prime ∧ m * m < p ∧ p < m * m + m := by
  interval_cases m
  · exact exists_340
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
private theorem exists_block_360_379 (m : ℕ) (hlo : 360 ≤ m) (hhi : m ≤ 379) :
    ∃ p : ℕ, p.Prime ∧ m * m < p ∧ p < m * m + m := by
  interval_cases m
  · exact exists_360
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
private theorem exists_block_380_399 (m : ℕ) (hlo : 380 ≤ m) (hhi : m ≤ 399) :
    ∃ p : ℕ, p.Prime ∧ m * m < p ∧ p < m * m + m := by
  interval_cases m
  · exact exists_380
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
private theorem exists_block_400_419 (m : ℕ) (hlo : 400 ≤ m) (hhi : m ≤ 419) :
    ∃ p : ℕ, p.Prime ∧ m * m < p ∧ p < m * m + m := by
  interval_cases m
  · exact exists_400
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
private theorem exists_block_420_439 (m : ℕ) (hlo : 420 ≤ m) (hhi : m ≤ 439) :
    ∃ p : ℕ, p.Prime ∧ m * m < p ∧ p < m * m + m := by
  interval_cases m
  · exact exists_420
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
private theorem exists_block_440_449 (m : ℕ) (hlo : 440 ≤ m) (hhi : m ≤ 449) :
    ∃ p : ℕ, p.Prime ∧ m * m < p ∧ p < m * m + m := by
  interval_cases m
  · exact exists_440
  · exact exists_441
  · exact exists_442
  · exact exists_443
  · exact exists_444
  · exact exists_445
  · exact exists_446
  · exact exists_447
  · exact exists_448
  · exact exists_449

private theorem exists_of_range (m : ℕ) (hn : 299 < m) (hN : m ≤ 449) :
    ∃ p : ℕ, p.Prime ∧ m * m < p ∧ p < m * m + m := by
  rcases Nat.lt_or_ge m 320 with h320 | h320
  · exact exists_block_300_319 m (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h320)
  rcases Nat.lt_or_ge m 340 with h340 | h340
  · exact exists_block_320_339 m h320 (Nat.lt_succ_iff.mp h340)
  rcases Nat.lt_or_ge m 360 with h360 | h360
  · exact exists_block_340_359 m h340 (Nat.lt_succ_iff.mp h360)
  rcases Nat.lt_or_ge m 380 with h380 | h380
  · exact exists_block_360_379 m h360 (Nat.lt_succ_iff.mp h380)
  rcases Nat.lt_or_ge m 400 with h400 | h400
  · exact exists_block_380_399 m h380 (Nat.lt_succ_iff.mp h400)
  rcases Nat.lt_or_ge m 420 with h420 | h420
  · exact exists_block_400_419 m h400 (Nat.lt_succ_iff.mp h420)
  rcases Nat.lt_or_ge m 440 with h440 | h440
  · exact exists_block_420_439 m h420 (Nat.lt_succ_iff.mp h440)
  exact exists_block_440_449 m h440 hN

def H1 : Prop :=
  ∀ m : ℕ, 300 ≤ m → m ≤ 449 → ∃ p : ℕ, p.Prime ∧ m * m < p ∧ p < m * m + m

def H2 : Prop :=
  ∀ m : ℕ, 449 < m → ∃ p : ℕ, p.Prime ∧ m * m < p ∧ p < m * m + m

theorem H1_holds : H1 := by
  intro m hn hN
  exact exists_of_range m hn hN

theorem main : H1 → H2 → OMA.R_oeis_a002620_R2.H1 := by
  intro h1 h2 m hm
  rcases Nat.lt_or_ge 449 m with h | h
  · exact h2 m h
  · exact h1 m hm h

end OMA.R_oeis_a002620_R2_H1_R1
