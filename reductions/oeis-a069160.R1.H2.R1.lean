import OMAReductions.R_oeis_a069160_R1
import Mathlib

/-
  Every n with 300 < n ≤ 450 has a prime strictly between n^2 and (n+1)^2.
  The leftover is the same claim for every n > 450.
-/

namespace OMA.R_oeis_a069160_R1_H2_R1

private theorem exists_301 :
    ∃ p : ℕ, Nat.Prime p ∧ 301 ^ 2 < p ∧ p < (301 + 1) ^ 2 := by
  refine ⟨90617, by norm_num, by decide, by decide⟩
private theorem exists_302 :
    ∃ p : ℕ, Nat.Prime p ∧ 302 ^ 2 < p ∧ p < (302 + 1) ^ 2 := by
  refine ⟨91229, by norm_num, by decide, by decide⟩
private theorem exists_303 :
    ∃ p : ℕ, Nat.Prime p ∧ 303 ^ 2 < p ∧ p < (303 + 1) ^ 2 := by
  refine ⟨91811, by norm_num, by decide, by decide⟩
private theorem exists_304 :
    ∃ p : ℕ, Nat.Prime p ∧ 304 ^ 2 < p ∧ p < (304 + 1) ^ 2 := by
  refine ⟨92419, by norm_num, by decide, by decide⟩
private theorem exists_305 :
    ∃ p : ℕ, Nat.Prime p ∧ 305 ^ 2 < p ∧ p < (305 + 1) ^ 2 := by
  refine ⟨93047, by norm_num, by decide, by decide⟩
private theorem exists_306 :
    ∃ p : ℕ, Nat.Prime p ∧ 306 ^ 2 < p ∧ p < (306 + 1) ^ 2 := by
  refine ⟨93637, by norm_num, by decide, by decide⟩
private theorem exists_307 :
    ∃ p : ℕ, Nat.Prime p ∧ 307 ^ 2 < p ∧ p < (307 + 1) ^ 2 := by
  refine ⟨94253, by norm_num, by decide, by decide⟩
private theorem exists_308 :
    ∃ p : ℕ, Nat.Prime p ∧ 308 ^ 2 < p ∧ p < (308 + 1) ^ 2 := by
  refine ⟨94873, by norm_num, by decide, by decide⟩
private theorem exists_309 :
    ∃ p : ℕ, Nat.Prime p ∧ 309 ^ 2 < p ∧ p < (309 + 1) ^ 2 := by
  refine ⟨95483, by norm_num, by decide, by decide⟩
private theorem exists_310 :
    ∃ p : ℕ, Nat.Prime p ∧ 310 ^ 2 < p ∧ p < (310 + 1) ^ 2 := by
  refine ⟨96137, by norm_num, by decide, by decide⟩
private theorem exists_311 :
    ∃ p : ℕ, Nat.Prime p ∧ 311 ^ 2 < p ∧ p < (311 + 1) ^ 2 := by
  refine ⟨96731, by norm_num, by decide, by decide⟩
private theorem exists_312 :
    ∃ p : ℕ, Nat.Prime p ∧ 312 ^ 2 < p ∧ p < (312 + 1) ^ 2 := by
  refine ⟨97367, by norm_num, by decide, by decide⟩
private theorem exists_313 :
    ∃ p : ℕ, Nat.Prime p ∧ 313 ^ 2 < p ∧ p < (313 + 1) ^ 2 := by
  refine ⟨97973, by norm_num, by decide, by decide⟩
private theorem exists_314 :
    ∃ p : ℕ, Nat.Prime p ∧ 314 ^ 2 < p ∧ p < (314 + 1) ^ 2 := by
  refine ⟨98597, by norm_num, by decide, by decide⟩
private theorem exists_315 :
    ∃ p : ℕ, Nat.Prime p ∧ 315 ^ 2 < p ∧ p < (315 + 1) ^ 2 := by
  refine ⟨99233, by norm_num, by decide, by decide⟩
private theorem exists_316 :
    ∃ p : ℕ, Nat.Prime p ∧ 316 ^ 2 < p ∧ p < (316 + 1) ^ 2 := by
  refine ⟨99859, by norm_num, by decide, by decide⟩
private theorem exists_317 :
    ∃ p : ℕ, Nat.Prime p ∧ 317 ^ 2 < p ∧ p < (317 + 1) ^ 2 := by
  refine ⟨100493, by norm_num, by decide, by decide⟩
private theorem exists_318 :
    ∃ p : ℕ, Nat.Prime p ∧ 318 ^ 2 < p ∧ p < (318 + 1) ^ 2 := by
  refine ⟨101141, by norm_num, by decide, by decide⟩
private theorem exists_319 :
    ∃ p : ℕ, Nat.Prime p ∧ 319 ^ 2 < p ∧ p < (319 + 1) ^ 2 := by
  refine ⟨101771, by norm_num, by decide, by decide⟩
private theorem exists_320 :
    ∃ p : ℕ, Nat.Prime p ∧ 320 ^ 2 < p ∧ p < (320 + 1) ^ 2 := by
  refine ⟨102407, by norm_num, by decide, by decide⟩
private theorem exists_321 :
    ∃ p : ℕ, Nat.Prime p ∧ 321 ^ 2 < p ∧ p < (321 + 1) ^ 2 := by
  refine ⟨103043, by norm_num, by decide, by decide⟩
private theorem exists_322 :
    ∃ p : ℕ, Nat.Prime p ∧ 322 ^ 2 < p ∧ p < (322 + 1) ^ 2 := by
  refine ⟨103687, by norm_num, by decide, by decide⟩
private theorem exists_323 :
    ∃ p : ℕ, Nat.Prime p ∧ 323 ^ 2 < p ∧ p < (323 + 1) ^ 2 := by
  refine ⟨104347, by norm_num, by decide, by decide⟩
private theorem exists_324 :
    ∃ p : ℕ, Nat.Prime p ∧ 324 ^ 2 < p ∧ p < (324 + 1) ^ 2 := by
  refine ⟨104987, by norm_num, by decide, by decide⟩
private theorem exists_325 :
    ∃ p : ℕ, Nat.Prime p ∧ 325 ^ 2 < p ∧ p < (325 + 1) ^ 2 := by
  refine ⟨105649, by norm_num, by decide, by decide⟩
private theorem exists_326 :
    ∃ p : ℕ, Nat.Prime p ∧ 326 ^ 2 < p ∧ p < (326 + 1) ^ 2 := by
  refine ⟨106277, by norm_num, by decide, by decide⟩
private theorem exists_327 :
    ∃ p : ℕ, Nat.Prime p ∧ 327 ^ 2 < p ∧ p < (327 + 1) ^ 2 := by
  refine ⟨106937, by norm_num, by decide, by decide⟩
private theorem exists_328 :
    ∃ p : ℕ, Nat.Prime p ∧ 328 ^ 2 < p ∧ p < (328 + 1) ^ 2 := by
  refine ⟨107599, by norm_num, by decide, by decide⟩
private theorem exists_329 :
    ∃ p : ℕ, Nat.Prime p ∧ 329 ^ 2 < p ∧ p < (329 + 1) ^ 2 := by
  refine ⟨108247, by norm_num, by decide, by decide⟩
private theorem exists_330 :
    ∃ p : ℕ, Nat.Prime p ∧ 330 ^ 2 < p ∧ p < (330 + 1) ^ 2 := by
  refine ⟨108907, by norm_num, by decide, by decide⟩
private theorem exists_331 :
    ∃ p : ℕ, Nat.Prime p ∧ 331 ^ 2 < p ∧ p < (331 + 1) ^ 2 := by
  refine ⟨109567, by norm_num, by decide, by decide⟩
private theorem exists_332 :
    ∃ p : ℕ, Nat.Prime p ∧ 332 ^ 2 < p ∧ p < (332 + 1) ^ 2 := by
  refine ⟨110233, by norm_num, by decide, by decide⟩
private theorem exists_333 :
    ∃ p : ℕ, Nat.Prime p ∧ 333 ^ 2 < p ∧ p < (333 + 1) ^ 2 := by
  refine ⟨110899, by norm_num, by decide, by decide⟩
private theorem exists_334 :
    ∃ p : ℕ, Nat.Prime p ∧ 334 ^ 2 < p ∧ p < (334 + 1) ^ 2 := by
  refine ⟨111577, by norm_num, by decide, by decide⟩
private theorem exists_335 :
    ∃ p : ℕ, Nat.Prime p ∧ 335 ^ 2 < p ∧ p < (335 + 1) ^ 2 := by
  refine ⟨112237, by norm_num, by decide, by decide⟩
private theorem exists_336 :
    ∃ p : ℕ, Nat.Prime p ∧ 336 ^ 2 < p ∧ p < (336 + 1) ^ 2 := by
  refine ⟨112901, by norm_num, by decide, by decide⟩
private theorem exists_337 :
    ∃ p : ℕ, Nat.Prime p ∧ 337 ^ 2 < p ∧ p < (337 + 1) ^ 2 := by
  refine ⟨113591, by norm_num, by decide, by decide⟩
private theorem exists_338 :
    ∃ p : ℕ, Nat.Prime p ∧ 338 ^ 2 < p ∧ p < (338 + 1) ^ 2 := by
  refine ⟨114259, by norm_num, by decide, by decide⟩
private theorem exists_339 :
    ∃ p : ℕ, Nat.Prime p ∧ 339 ^ 2 < p ∧ p < (339 + 1) ^ 2 := by
  refine ⟨114941, by norm_num, by decide, by decide⟩
private theorem exists_340 :
    ∃ p : ℕ, Nat.Prime p ∧ 340 ^ 2 < p ∧ p < (340 + 1) ^ 2 := by
  refine ⟨115601, by norm_num, by decide, by decide⟩
private theorem exists_341 :
    ∃ p : ℕ, Nat.Prime p ∧ 341 ^ 2 < p ∧ p < (341 + 1) ^ 2 := by
  refine ⟨116293, by norm_num, by decide, by decide⟩
private theorem exists_342 :
    ∃ p : ℕ, Nat.Prime p ∧ 342 ^ 2 < p ∧ p < (342 + 1) ^ 2 := by
  refine ⟨116969, by norm_num, by decide, by decide⟩
private theorem exists_343 :
    ∃ p : ℕ, Nat.Prime p ∧ 343 ^ 2 < p ∧ p < (343 + 1) ^ 2 := by
  refine ⟨117659, by norm_num, by decide, by decide⟩
private theorem exists_344 :
    ∃ p : ℕ, Nat.Prime p ∧ 344 ^ 2 < p ∧ p < (344 + 1) ^ 2 := by
  refine ⟨118343, by norm_num, by decide, by decide⟩
private theorem exists_345 :
    ∃ p : ℕ, Nat.Prime p ∧ 345 ^ 2 < p ∧ p < (345 + 1) ^ 2 := by
  refine ⟨119027, by norm_num, by decide, by decide⟩
private theorem exists_346 :
    ∃ p : ℕ, Nat.Prime p ∧ 346 ^ 2 < p ∧ p < (346 + 1) ^ 2 := by
  refine ⟨119723, by norm_num, by decide, by decide⟩
private theorem exists_347 :
    ∃ p : ℕ, Nat.Prime p ∧ 347 ^ 2 < p ∧ p < (347 + 1) ^ 2 := by
  refine ⟨120413, by norm_num, by decide, by decide⟩
private theorem exists_348 :
    ∃ p : ℕ, Nat.Prime p ∧ 348 ^ 2 < p ∧ p < (348 + 1) ^ 2 := by
  refine ⟨121123, by norm_num, by decide, by decide⟩
private theorem exists_349 :
    ∃ p : ℕ, Nat.Prime p ∧ 349 ^ 2 < p ∧ p < (349 + 1) ^ 2 := by
  refine ⟨121843, by norm_num, by decide, by decide⟩
private theorem exists_350 :
    ∃ p : ℕ, Nat.Prime p ∧ 350 ^ 2 < p ∧ p < (350 + 1) ^ 2 := by
  refine ⟨122501, by norm_num, by decide, by decide⟩
private theorem exists_351 :
    ∃ p : ℕ, Nat.Prime p ∧ 351 ^ 2 < p ∧ p < (351 + 1) ^ 2 := by
  refine ⟨123203, by norm_num, by decide, by decide⟩
private theorem exists_352 :
    ∃ p : ℕ, Nat.Prime p ∧ 352 ^ 2 < p ∧ p < (352 + 1) ^ 2 := by
  refine ⟨123911, by norm_num, by decide, by decide⟩
private theorem exists_353 :
    ∃ p : ℕ, Nat.Prime p ∧ 353 ^ 2 < p ∧ p < (353 + 1) ^ 2 := by
  refine ⟨124633, by norm_num, by decide, by decide⟩
private theorem exists_354 :
    ∃ p : ℕ, Nat.Prime p ∧ 354 ^ 2 < p ∧ p < (354 + 1) ^ 2 := by
  refine ⟨125329, by norm_num, by decide, by decide⟩
private theorem exists_355 :
    ∃ p : ℕ, Nat.Prime p ∧ 355 ^ 2 < p ∧ p < (355 + 1) ^ 2 := by
  refine ⟨126031, by norm_num, by decide, by decide⟩
private theorem exists_356 :
    ∃ p : ℕ, Nat.Prime p ∧ 356 ^ 2 < p ∧ p < (356 + 1) ^ 2 := by
  refine ⟨126739, by norm_num, by decide, by decide⟩
private theorem exists_357 :
    ∃ p : ℕ, Nat.Prime p ∧ 357 ^ 2 < p ∧ p < (357 + 1) ^ 2 := by
  refine ⟨127453, by norm_num, by decide, by decide⟩
private theorem exists_358 :
    ∃ p : ℕ, Nat.Prime p ∧ 358 ^ 2 < p ∧ p < (358 + 1) ^ 2 := by
  refine ⟨128173, by norm_num, by decide, by decide⟩
private theorem exists_359 :
    ∃ p : ℕ, Nat.Prime p ∧ 359 ^ 2 < p ∧ p < (359 + 1) ^ 2 := by
  refine ⟨128903, by norm_num, by decide, by decide⟩
private theorem exists_360 :
    ∃ p : ℕ, Nat.Prime p ∧ 360 ^ 2 < p ∧ p < (360 + 1) ^ 2 := by
  refine ⟨129607, by norm_num, by decide, by decide⟩
private theorem exists_361 :
    ∃ p : ℕ, Nat.Prime p ∧ 361 ^ 2 < p ∧ p < (361 + 1) ^ 2 := by
  refine ⟨130337, by norm_num, by decide, by decide⟩
private theorem exists_362 :
    ∃ p : ℕ, Nat.Prime p ∧ 362 ^ 2 < p ∧ p < (362 + 1) ^ 2 := by
  refine ⟨131059, by norm_num, by decide, by decide⟩
private theorem exists_363 :
    ∃ p : ℕ, Nat.Prime p ∧ 363 ^ 2 < p ∧ p < (363 + 1) ^ 2 := by
  refine ⟨131771, by norm_num, by decide, by decide⟩
private theorem exists_364 :
    ∃ p : ℕ, Nat.Prime p ∧ 364 ^ 2 < p ∧ p < (364 + 1) ^ 2 := by
  refine ⟨132499, by norm_num, by decide, by decide⟩
private theorem exists_365 :
    ∃ p : ℕ, Nat.Prime p ∧ 365 ^ 2 < p ∧ p < (365 + 1) ^ 2 := by
  refine ⟨133241, by norm_num, by decide, by decide⟩
private theorem exists_366 :
    ∃ p : ℕ, Nat.Prime p ∧ 366 ^ 2 < p ∧ p < (366 + 1) ^ 2 := by
  refine ⟨133963, by norm_num, by decide, by decide⟩
private theorem exists_367 :
    ∃ p : ℕ, Nat.Prime p ∧ 367 ^ 2 < p ∧ p < (367 + 1) ^ 2 := by
  refine ⟨134699, by norm_num, by decide, by decide⟩
private theorem exists_368 :
    ∃ p : ℕ, Nat.Prime p ∧ 368 ^ 2 < p ∧ p < (368 + 1) ^ 2 := by
  refine ⟨135427, by norm_num, by decide, by decide⟩
private theorem exists_369 :
    ∃ p : ℕ, Nat.Prime p ∧ 369 ^ 2 < p ∧ p < (369 + 1) ^ 2 := by
  refine ⟨136163, by norm_num, by decide, by decide⟩
private theorem exists_370 :
    ∃ p : ℕ, Nat.Prime p ∧ 370 ^ 2 < p ∧ p < (370 + 1) ^ 2 := by
  refine ⟨136943, by norm_num, by decide, by decide⟩
private theorem exists_371 :
    ∃ p : ℕ, Nat.Prime p ∧ 371 ^ 2 < p ∧ p < (371 + 1) ^ 2 := by
  refine ⟨137653, by norm_num, by decide, by decide⟩
private theorem exists_372 :
    ∃ p : ℕ, Nat.Prime p ∧ 372 ^ 2 < p ∧ p < (372 + 1) ^ 2 := by
  refine ⟨138389, by norm_num, by decide, by decide⟩
private theorem exists_373 :
    ∃ p : ℕ, Nat.Prime p ∧ 373 ^ 2 < p ∧ p < (373 + 1) ^ 2 := by
  refine ⟨139133, by norm_num, by decide, by decide⟩
private theorem exists_374 :
    ∃ p : ℕ, Nat.Prime p ∧ 374 ^ 2 < p ∧ p < (374 + 1) ^ 2 := by
  refine ⟨139883, by norm_num, by decide, by decide⟩
private theorem exists_375 :
    ∃ p : ℕ, Nat.Prime p ∧ 375 ^ 2 < p ∧ p < (375 + 1) ^ 2 := by
  refine ⟨140627, by norm_num, by decide, by decide⟩
private theorem exists_376 :
    ∃ p : ℕ, Nat.Prime p ∧ 376 ^ 2 < p ∧ p < (376 + 1) ^ 2 := by
  refine ⟨141397, by norm_num, by decide, by decide⟩
private theorem exists_377 :
    ∃ p : ℕ, Nat.Prime p ∧ 377 ^ 2 < p ∧ p < (377 + 1) ^ 2 := by
  refine ⟨142151, by norm_num, by decide, by decide⟩
private theorem exists_378 :
    ∃ p : ℕ, Nat.Prime p ∧ 378 ^ 2 < p ∧ p < (378 + 1) ^ 2 := by
  refine ⟨142897, by norm_num, by decide, by decide⟩
private theorem exists_379 :
    ∃ p : ℕ, Nat.Prime p ∧ 379 ^ 2 < p ∧ p < (379 + 1) ^ 2 := by
  refine ⟨143651, by norm_num, by decide, by decide⟩
private theorem exists_380 :
    ∃ p : ℕ, Nat.Prime p ∧ 380 ^ 2 < p ∧ p < (380 + 1) ^ 2 := by
  refine ⟨144407, by norm_num, by decide, by decide⟩
private theorem exists_381 :
    ∃ p : ℕ, Nat.Prime p ∧ 381 ^ 2 < p ∧ p < (381 + 1) ^ 2 := by
  refine ⟨145177, by norm_num, by decide, by decide⟩
private theorem exists_382 :
    ∃ p : ℕ, Nat.Prime p ∧ 382 ^ 2 < p ∧ p < (382 + 1) ^ 2 := by
  refine ⟨145931, by norm_num, by decide, by decide⟩
private theorem exists_383 :
    ∃ p : ℕ, Nat.Prime p ∧ 383 ^ 2 < p ∧ p < (383 + 1) ^ 2 := by
  refine ⟨146701, by norm_num, by decide, by decide⟩
private theorem exists_384 :
    ∃ p : ℕ, Nat.Prime p ∧ 384 ^ 2 < p ∧ p < (384 + 1) ^ 2 := by
  refine ⟨147457, by norm_num, by decide, by decide⟩
private theorem exists_385 :
    ∃ p : ℕ, Nat.Prime p ∧ 385 ^ 2 < p ∧ p < (385 + 1) ^ 2 := by
  refine ⟨148229, by norm_num, by decide, by decide⟩
private theorem exists_386 :
    ∃ p : ℕ, Nat.Prime p ∧ 386 ^ 2 < p ∧ p < (386 + 1) ^ 2 := by
  refine ⟨148997, by norm_num, by decide, by decide⟩
private theorem exists_387 :
    ∃ p : ℕ, Nat.Prime p ∧ 387 ^ 2 < p ∧ p < (387 + 1) ^ 2 := by
  refine ⟨149771, by norm_num, by decide, by decide⟩
private theorem exists_388 :
    ∃ p : ℕ, Nat.Prime p ∧ 388 ^ 2 < p ∧ p < (388 + 1) ^ 2 := by
  refine ⟨150551, by norm_num, by decide, by decide⟩
private theorem exists_389 :
    ∃ p : ℕ, Nat.Prime p ∧ 389 ^ 2 < p ∧ p < (389 + 1) ^ 2 := by
  refine ⟨151337, by norm_num, by decide, by decide⟩
private theorem exists_390 :
    ∃ p : ℕ, Nat.Prime p ∧ 390 ^ 2 < p ∧ p < (390 + 1) ^ 2 := by
  refine ⟨152111, by norm_num, by decide, by decide⟩
private theorem exists_391 :
    ∃ p : ℕ, Nat.Prime p ∧ 391 ^ 2 < p ∧ p < (391 + 1) ^ 2 := by
  refine ⟨152897, by norm_num, by decide, by decide⟩
private theorem exists_392 :
    ∃ p : ℕ, Nat.Prime p ∧ 392 ^ 2 < p ∧ p < (392 + 1) ^ 2 := by
  refine ⟨153689, by norm_num, by decide, by decide⟩
private theorem exists_393 :
    ∃ p : ℕ, Nat.Prime p ∧ 393 ^ 2 < p ∧ p < (393 + 1) ^ 2 := by
  refine ⟨154459, by norm_num, by decide, by decide⟩
private theorem exists_394 :
    ∃ p : ℕ, Nat.Prime p ∧ 394 ^ 2 < p ∧ p < (394 + 1) ^ 2 := by
  refine ⟨155251, by norm_num, by decide, by decide⟩
private theorem exists_395 :
    ∃ p : ℕ, Nat.Prime p ∧ 395 ^ 2 < p ∧ p < (395 + 1) ^ 2 := by
  refine ⟨156041, by norm_num, by decide, by decide⟩
private theorem exists_396 :
    ∃ p : ℕ, Nat.Prime p ∧ 396 ^ 2 < p ∧ p < (396 + 1) ^ 2 := by
  refine ⟨156817, by norm_num, by decide, by decide⟩
private theorem exists_397 :
    ∃ p : ℕ, Nat.Prime p ∧ 397 ^ 2 < p ∧ p < (397 + 1) ^ 2 := by
  refine ⟨157627, by norm_num, by decide, by decide⟩
private theorem exists_398 :
    ∃ p : ℕ, Nat.Prime p ∧ 398 ^ 2 < p ∧ p < (398 + 1) ^ 2 := by
  refine ⟨158407, by norm_num, by decide, by decide⟩
private theorem exists_399 :
    ∃ p : ℕ, Nat.Prime p ∧ 399 ^ 2 < p ∧ p < (399 + 1) ^ 2 := by
  refine ⟨159209, by norm_num, by decide, by decide⟩
private theorem exists_400 :
    ∃ p : ℕ, Nat.Prime p ∧ 400 ^ 2 < p ∧ p < (400 + 1) ^ 2 := by
  refine ⟨160001, by norm_num, by decide, by decide⟩
private theorem exists_401 :
    ∃ p : ℕ, Nat.Prime p ∧ 401 ^ 2 < p ∧ p < (401 + 1) ^ 2 := by
  refine ⟨160807, by norm_num, by decide, by decide⟩
private theorem exists_402 :
    ∃ p : ℕ, Nat.Prime p ∧ 402 ^ 2 < p ∧ p < (402 + 1) ^ 2 := by
  refine ⟨161611, by norm_num, by decide, by decide⟩
private theorem exists_403 :
    ∃ p : ℕ, Nat.Prime p ∧ 403 ^ 2 < p ∧ p < (403 + 1) ^ 2 := by
  refine ⟨162413, by norm_num, by decide, by decide⟩
private theorem exists_404 :
    ∃ p : ℕ, Nat.Prime p ∧ 404 ^ 2 < p ∧ p < (404 + 1) ^ 2 := by
  refine ⟨163223, by norm_num, by decide, by decide⟩
private theorem exists_405 :
    ∃ p : ℕ, Nat.Prime p ∧ 405 ^ 2 < p ∧ p < (405 + 1) ^ 2 := by
  refine ⟨164039, by norm_num, by decide, by decide⟩
private theorem exists_406 :
    ∃ p : ℕ, Nat.Prime p ∧ 406 ^ 2 < p ∧ p < (406 + 1) ^ 2 := by
  refine ⟨164837, by norm_num, by decide, by decide⟩
private theorem exists_407 :
    ∃ p : ℕ, Nat.Prime p ∧ 407 ^ 2 < p ∧ p < (407 + 1) ^ 2 := by
  refine ⟨165653, by norm_num, by decide, by decide⟩
private theorem exists_408 :
    ∃ p : ℕ, Nat.Prime p ∧ 408 ^ 2 < p ∧ p < (408 + 1) ^ 2 := by
  refine ⟨166471, by norm_num, by decide, by decide⟩
private theorem exists_409 :
    ∃ p : ℕ, Nat.Prime p ∧ 409 ^ 2 < p ∧ p < (409 + 1) ^ 2 := by
  refine ⟨167309, by norm_num, by decide, by decide⟩
private theorem exists_410 :
    ∃ p : ℕ, Nat.Prime p ∧ 410 ^ 2 < p ∧ p < (410 + 1) ^ 2 := by
  refine ⟨168109, by norm_num, by decide, by decide⟩
private theorem exists_411 :
    ∃ p : ℕ, Nat.Prime p ∧ 411 ^ 2 < p ∧ p < (411 + 1) ^ 2 := by
  refine ⟨168937, by norm_num, by decide, by decide⟩
private theorem exists_412 :
    ∃ p : ℕ, Nat.Prime p ∧ 412 ^ 2 < p ∧ p < (412 + 1) ^ 2 := by
  refine ⟨169751, by norm_num, by decide, by decide⟩
private theorem exists_413 :
    ∃ p : ℕ, Nat.Prime p ∧ 413 ^ 2 < p ∧ p < (413 + 1) ^ 2 := by
  refine ⟨170579, by norm_num, by decide, by decide⟩
private theorem exists_414 :
    ∃ p : ℕ, Nat.Prime p ∧ 414 ^ 2 < p ∧ p < (414 + 1) ^ 2 := by
  refine ⟨171401, by norm_num, by decide, by decide⟩
private theorem exists_415 :
    ∃ p : ℕ, Nat.Prime p ∧ 415 ^ 2 < p ∧ p < (415 + 1) ^ 2 := by
  refine ⟨172243, by norm_num, by decide, by decide⟩
private theorem exists_416 :
    ∃ p : ℕ, Nat.Prime p ∧ 416 ^ 2 < p ∧ p < (416 + 1) ^ 2 := by
  refine ⟨173059, by norm_num, by decide, by decide⟩
private theorem exists_417 :
    ∃ p : ℕ, Nat.Prime p ∧ 417 ^ 2 < p ∧ p < (417 + 1) ^ 2 := by
  refine ⟨173891, by norm_num, by decide, by decide⟩
private theorem exists_418 :
    ∃ p : ℕ, Nat.Prime p ∧ 418 ^ 2 < p ∧ p < (418 + 1) ^ 2 := by
  refine ⟨174737, by norm_num, by decide, by decide⟩
private theorem exists_419 :
    ∃ p : ℕ, Nat.Prime p ∧ 419 ^ 2 < p ∧ p < (419 + 1) ^ 2 := by
  refine ⟨175573, by norm_num, by decide, by decide⟩
private theorem exists_420 :
    ∃ p : ℕ, Nat.Prime p ∧ 420 ^ 2 < p ∧ p < (420 + 1) ^ 2 := by
  refine ⟨176401, by norm_num, by decide, by decide⟩
private theorem exists_421 :
    ∃ p : ℕ, Nat.Prime p ∧ 421 ^ 2 < p ∧ p < (421 + 1) ^ 2 := by
  refine ⟨177257, by norm_num, by decide, by decide⟩
private theorem exists_422 :
    ∃ p : ℕ, Nat.Prime p ∧ 422 ^ 2 < p ∧ p < (422 + 1) ^ 2 := by
  refine ⟨178091, by norm_num, by decide, by decide⟩
private theorem exists_423 :
    ∃ p : ℕ, Nat.Prime p ∧ 423 ^ 2 < p ∧ p < (423 + 1) ^ 2 := by
  refine ⟨178931, by norm_num, by decide, by decide⟩
private theorem exists_424 :
    ∃ p : ℕ, Nat.Prime p ∧ 424 ^ 2 < p ∧ p < (424 + 1) ^ 2 := by
  refine ⟨179779, by norm_num, by decide, by decide⟩
private theorem exists_425 :
    ∃ p : ℕ, Nat.Prime p ∧ 425 ^ 2 < p ∧ p < (425 + 1) ^ 2 := by
  refine ⟨180629, by norm_num, by decide, by decide⟩
private theorem exists_426 :
    ∃ p : ℕ, Nat.Prime p ∧ 426 ^ 2 < p ∧ p < (426 + 1) ^ 2 := by
  refine ⟨181499, by norm_num, by decide, by decide⟩
private theorem exists_427 :
    ∃ p : ℕ, Nat.Prime p ∧ 427 ^ 2 < p ∧ p < (427 + 1) ^ 2 := by
  refine ⟨182333, by norm_num, by decide, by decide⟩
private theorem exists_428 :
    ∃ p : ℕ, Nat.Prime p ∧ 428 ^ 2 < p ∧ p < (428 + 1) ^ 2 := by
  refine ⟨183191, by norm_num, by decide, by decide⟩
private theorem exists_429 :
    ∃ p : ℕ, Nat.Prime p ∧ 429 ^ 2 < p ∧ p < (429 + 1) ^ 2 := by
  refine ⟨184043, by norm_num, by decide, by decide⟩
private theorem exists_430 :
    ∃ p : ℕ, Nat.Prime p ∧ 430 ^ 2 < p ∧ p < (430 + 1) ^ 2 := by
  refine ⟨184901, by norm_num, by decide, by decide⟩
private theorem exists_431 :
    ∃ p : ℕ, Nat.Prime p ∧ 431 ^ 2 < p ∧ p < (431 + 1) ^ 2 := by
  refine ⟨185767, by norm_num, by decide, by decide⟩
private theorem exists_432 :
    ∃ p : ℕ, Nat.Prime p ∧ 432 ^ 2 < p ∧ p < (432 + 1) ^ 2 := by
  refine ⟨186629, by norm_num, by decide, by decide⟩
private theorem exists_433 :
    ∃ p : ℕ, Nat.Prime p ∧ 433 ^ 2 < p ∧ p < (433 + 1) ^ 2 := by
  refine ⟨187507, by norm_num, by decide, by decide⟩
private theorem exists_434 :
    ∃ p : ℕ, Nat.Prime p ∧ 434 ^ 2 < p ∧ p < (434 + 1) ^ 2 := by
  refine ⟨188359, by norm_num, by decide, by decide⟩
private theorem exists_435 :
    ∃ p : ℕ, Nat.Prime p ∧ 435 ^ 2 < p ∧ p < (435 + 1) ^ 2 := by
  refine ⟨189229, by norm_num, by decide, by decide⟩
private theorem exists_436 :
    ∃ p : ℕ, Nat.Prime p ∧ 436 ^ 2 < p ∧ p < (436 + 1) ^ 2 := by
  refine ⟨190097, by norm_num, by decide, by decide⟩
private theorem exists_437 :
    ∃ p : ℕ, Nat.Prime p ∧ 437 ^ 2 < p ∧ p < (437 + 1) ^ 2 := by
  refine ⟨190979, by norm_num, by decide, by decide⟩
private theorem exists_438 :
    ∃ p : ℕ, Nat.Prime p ∧ 438 ^ 2 < p ∧ p < (438 + 1) ^ 2 := by
  refine ⟨191861, by norm_num, by decide, by decide⟩
private theorem exists_439 :
    ∃ p : ℕ, Nat.Prime p ∧ 439 ^ 2 < p ∧ p < (439 + 1) ^ 2 := by
  refine ⟨192737, by norm_num, by decide, by decide⟩
private theorem exists_440 :
    ∃ p : ℕ, Nat.Prime p ∧ 440 ^ 2 < p ∧ p < (440 + 1) ^ 2 := by
  refine ⟨193601, by norm_num, by decide, by decide⟩
private theorem exists_441 :
    ∃ p : ℕ, Nat.Prime p ∧ 441 ^ 2 < p ∧ p < (441 + 1) ^ 2 := by
  refine ⟨194483, by norm_num, by decide, by decide⟩
private theorem exists_442 :
    ∃ p : ℕ, Nat.Prime p ∧ 442 ^ 2 < p ∧ p < (442 + 1) ^ 2 := by
  refine ⟨195389, by norm_num, by decide, by decide⟩
private theorem exists_443 :
    ∃ p : ℕ, Nat.Prime p ∧ 443 ^ 2 < p ∧ p < (443 + 1) ^ 2 := by
  refine ⟨196271, by norm_num, by decide, by decide⟩
private theorem exists_444 :
    ∃ p : ℕ, Nat.Prime p ∧ 444 ^ 2 < p ∧ p < (444 + 1) ^ 2 := by
  refine ⟨197137, by norm_num, by decide, by decide⟩
private theorem exists_445 :
    ∃ p : ℕ, Nat.Prime p ∧ 445 ^ 2 < p ∧ p < (445 + 1) ^ 2 := by
  refine ⟨198031, by norm_num, by decide, by decide⟩
private theorem exists_446 :
    ∃ p : ℕ, Nat.Prime p ∧ 446 ^ 2 < p ∧ p < (446 + 1) ^ 2 := by
  refine ⟨198929, by norm_num, by decide, by decide⟩
private theorem exists_447 :
    ∃ p : ℕ, Nat.Prime p ∧ 447 ^ 2 < p ∧ p < (447 + 1) ^ 2 := by
  refine ⟨199811, by norm_num, by decide, by decide⟩
private theorem exists_448 :
    ∃ p : ℕ, Nat.Prime p ∧ 448 ^ 2 < p ∧ p < (448 + 1) ^ 2 := by
  refine ⟨200713, by norm_num, by decide, by decide⟩
private theorem exists_449 :
    ∃ p : ℕ, Nat.Prime p ∧ 449 ^ 2 < p ∧ p < (449 + 1) ^ 2 := by
  refine ⟨201611, by norm_num, by decide, by decide⟩
private theorem exists_450 :
    ∃ p : ℕ, Nat.Prime p ∧ 450 ^ 2 < p ∧ p < (450 + 1) ^ 2 := by
  refine ⟨202519, by norm_num, by decide, by decide⟩

private theorem exists_block_301_320 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 320) :
    ∃ p : ℕ, Nat.Prime p ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2 := by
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
    ∃ p : ℕ, Nat.Prime p ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2 := by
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
    ∃ p : ℕ, Nat.Prime p ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2 := by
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
    ∃ p : ℕ, Nat.Prime p ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2 := by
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
    ∃ p : ℕ, Nat.Prime p ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2 := by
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
    ∃ p : ℕ, Nat.Prime p ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2 := by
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
    ∃ p : ℕ, Nat.Prime p ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2 := by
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
    ∃ p : ℕ, Nat.Prime p ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2 := by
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
    ∃ p : ℕ, Nat.Prime p ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2 := by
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
  ∀ n : ℕ, 300 < n → n ≤ 450 → 1 ≤ n → ∃ p : ℕ, Nat.Prime p ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2

def H2 : Prop :=
  ∀ n : ℕ, 450 < n → 1 ≤ n → ∃ p : ℕ, Nat.Prime p ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2

theorem H1_holds : H1 := by
  intro n hn hN _
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a069160_R1.H2 := by
  intro h1 h2 n hn h1n
  rcases Nat.lt_or_ge 450 n with h | h
  · exact h2 n h h1n
  · exact h1 n hn h h1n

end OMA.R_oeis_a069160_R1_H2_R1
