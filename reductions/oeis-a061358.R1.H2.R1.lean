import OMAReductions.R_oeis_a061358_R1
import Mathlib

/-
  Every n with 300 < n ≤ 450 has a prime pair q ≤ p with p + q = 2n, so a (2n) > 0.
  The leftover is every n > 450.
-/

namespace OMA.R_oeis_a061358_R1_H2_R1

theorem a_pos_of {m p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hqp : q ≤ p) (hs : p + q = m) :
    0 < OMA.S_oeis_a061358.a m := by
  rw [OMA.S_oeis_a061358.a]
  refine Finset.card_pos.mpr ⟨(p, q), ?_⟩
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, hp, hq, hqp, hs⟩

private theorem exists_301 : 0 < OMA.S_oeis_a061358.a (2 * 301) :=
  a_pos_of (p := 599) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_302 : 0 < OMA.S_oeis_a061358.a (2 * 302) :=
  a_pos_of (p := 601) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_303 : 0 < OMA.S_oeis_a061358.a (2 * 303) :=
  a_pos_of (p := 601) (q := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_304 : 0 < OMA.S_oeis_a061358.a (2 * 304) :=
  a_pos_of (p := 601) (q := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_305 : 0 < OMA.S_oeis_a061358.a (2 * 305) :=
  a_pos_of (p := 607) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_306 : 0 < OMA.S_oeis_a061358.a (2 * 306) :=
  a_pos_of (p := 607) (q := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_307 : 0 < OMA.S_oeis_a061358.a (2 * 307) :=
  a_pos_of (p := 607) (q := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_308 : 0 < OMA.S_oeis_a061358.a (2 * 308) :=
  a_pos_of (p := 613) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_309 : 0 < OMA.S_oeis_a061358.a (2 * 309) :=
  a_pos_of (p := 613) (q := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_310 : 0 < OMA.S_oeis_a061358.a (2 * 310) :=
  a_pos_of (p := 617) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_311 : 0 < OMA.S_oeis_a061358.a (2 * 311) :=
  a_pos_of (p := 619) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_312 : 0 < OMA.S_oeis_a061358.a (2 * 312) :=
  a_pos_of (p := 619) (q := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_313 : 0 < OMA.S_oeis_a061358.a (2 * 313) :=
  a_pos_of (p := 619) (q := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_314 : 0 < OMA.S_oeis_a061358.a (2 * 314) :=
  a_pos_of (p := 617) (q := 11) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_315 : 0 < OMA.S_oeis_a061358.a (2 * 315) :=
  a_pos_of (p := 619) (q := 11) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_316 : 0 < OMA.S_oeis_a061358.a (2 * 316) :=
  a_pos_of (p := 619) (q := 13) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_317 : 0 < OMA.S_oeis_a061358.a (2 * 317) :=
  a_pos_of (p := 631) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_318 : 0 < OMA.S_oeis_a061358.a (2 * 318) :=
  a_pos_of (p := 631) (q := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_319 : 0 < OMA.S_oeis_a061358.a (2 * 319) :=
  a_pos_of (p := 631) (q := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_320 : 0 < OMA.S_oeis_a061358.a (2 * 320) :=
  a_pos_of (p := 617) (q := 23) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_321 : 0 < OMA.S_oeis_a061358.a (2 * 321) :=
  a_pos_of (p := 631) (q := 11) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_322 : 0 < OMA.S_oeis_a061358.a (2 * 322) :=
  a_pos_of (p := 641) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_323 : 0 < OMA.S_oeis_a061358.a (2 * 323) :=
  a_pos_of (p := 643) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_324 : 0 < OMA.S_oeis_a061358.a (2 * 324) :=
  a_pos_of (p := 643) (q := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_325 : 0 < OMA.S_oeis_a061358.a (2 * 325) :=
  a_pos_of (p := 647) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_326 : 0 < OMA.S_oeis_a061358.a (2 * 326) :=
  a_pos_of (p := 647) (q := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_327 : 0 < OMA.S_oeis_a061358.a (2 * 327) :=
  a_pos_of (p := 647) (q := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_328 : 0 < OMA.S_oeis_a061358.a (2 * 328) :=
  a_pos_of (p := 653) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_329 : 0 < OMA.S_oeis_a061358.a (2 * 329) :=
  a_pos_of (p := 653) (q := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_330 : 0 < OMA.S_oeis_a061358.a (2 * 330) :=
  a_pos_of (p := 653) (q := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_331 : 0 < OMA.S_oeis_a061358.a (2 * 331) :=
  a_pos_of (p := 659) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_332 : 0 < OMA.S_oeis_a061358.a (2 * 332) :=
  a_pos_of (p := 661) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_333 : 0 < OMA.S_oeis_a061358.a (2 * 333) :=
  a_pos_of (p := 661) (q := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_334 : 0 < OMA.S_oeis_a061358.a (2 * 334) :=
  a_pos_of (p := 661) (q := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_335 : 0 < OMA.S_oeis_a061358.a (2 * 335) :=
  a_pos_of (p := 659) (q := 11) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_336 : 0 < OMA.S_oeis_a061358.a (2 * 336) :=
  a_pos_of (p := 661) (q := 11) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_337 : 0 < OMA.S_oeis_a061358.a (2 * 337) :=
  a_pos_of (p := 661) (q := 13) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_338 : 0 < OMA.S_oeis_a061358.a (2 * 338) :=
  a_pos_of (p := 673) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_339 : 0 < OMA.S_oeis_a061358.a (2 * 339) :=
  a_pos_of (p := 673) (q := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_340 : 0 < OMA.S_oeis_a061358.a (2 * 340) :=
  a_pos_of (p := 677) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_341 : 0 < OMA.S_oeis_a061358.a (2 * 341) :=
  a_pos_of (p := 677) (q := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_342 : 0 < OMA.S_oeis_a061358.a (2 * 342) :=
  a_pos_of (p := 677) (q := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_343 : 0 < OMA.S_oeis_a061358.a (2 * 343) :=
  a_pos_of (p := 683) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_344 : 0 < OMA.S_oeis_a061358.a (2 * 344) :=
  a_pos_of (p := 683) (q := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_345 : 0 < OMA.S_oeis_a061358.a (2 * 345) :=
  a_pos_of (p := 683) (q := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_346 : 0 < OMA.S_oeis_a061358.a (2 * 346) :=
  a_pos_of (p := 673) (q := 19) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_347 : 0 < OMA.S_oeis_a061358.a (2 * 347) :=
  a_pos_of (p := 691) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_348 : 0 < OMA.S_oeis_a061358.a (2 * 348) :=
  a_pos_of (p := 691) (q := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_349 : 0 < OMA.S_oeis_a061358.a (2 * 349) :=
  a_pos_of (p := 691) (q := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_350 : 0 < OMA.S_oeis_a061358.a (2 * 350) :=
  a_pos_of (p := 683) (q := 17) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_351 : 0 < OMA.S_oeis_a061358.a (2 * 351) :=
  a_pos_of (p := 691) (q := 11) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_352 : 0 < OMA.S_oeis_a061358.a (2 * 352) :=
  a_pos_of (p := 701) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_353 : 0 < OMA.S_oeis_a061358.a (2 * 353) :=
  a_pos_of (p := 701) (q := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_354 : 0 < OMA.S_oeis_a061358.a (2 * 354) :=
  a_pos_of (p := 701) (q := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_355 : 0 < OMA.S_oeis_a061358.a (2 * 355) :=
  a_pos_of (p := 691) (q := 19) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_356 : 0 < OMA.S_oeis_a061358.a (2 * 356) :=
  a_pos_of (p := 709) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_357 : 0 < OMA.S_oeis_a061358.a (2 * 357) :=
  a_pos_of (p := 709) (q := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_358 : 0 < OMA.S_oeis_a061358.a (2 * 358) :=
  a_pos_of (p := 709) (q := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_359 : 0 < OMA.S_oeis_a061358.a (2 * 359) :=
  a_pos_of (p := 701) (q := 17) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_360 : 0 < OMA.S_oeis_a061358.a (2 * 360) :=
  a_pos_of (p := 709) (q := 11) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_361 : 0 < OMA.S_oeis_a061358.a (2 * 361) :=
  a_pos_of (p := 719) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_362 : 0 < OMA.S_oeis_a061358.a (2 * 362) :=
  a_pos_of (p := 719) (q := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_363 : 0 < OMA.S_oeis_a061358.a (2 * 363) :=
  a_pos_of (p := 719) (q := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_364 : 0 < OMA.S_oeis_a061358.a (2 * 364) :=
  a_pos_of (p := 709) (q := 19) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_365 : 0 < OMA.S_oeis_a061358.a (2 * 365) :=
  a_pos_of (p := 727) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_366 : 0 < OMA.S_oeis_a061358.a (2 * 366) :=
  a_pos_of (p := 727) (q := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_367 : 0 < OMA.S_oeis_a061358.a (2 * 367) :=
  a_pos_of (p := 727) (q := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_368 : 0 < OMA.S_oeis_a061358.a (2 * 368) :=
  a_pos_of (p := 733) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_369 : 0 < OMA.S_oeis_a061358.a (2 * 369) :=
  a_pos_of (p := 733) (q := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_370 : 0 < OMA.S_oeis_a061358.a (2 * 370) :=
  a_pos_of (p := 733) (q := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_371 : 0 < OMA.S_oeis_a061358.a (2 * 371) :=
  a_pos_of (p := 739) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_372 : 0 < OMA.S_oeis_a061358.a (2 * 372) :=
  a_pos_of (p := 739) (q := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_373 : 0 < OMA.S_oeis_a061358.a (2 * 373) :=
  a_pos_of (p := 743) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_374 : 0 < OMA.S_oeis_a061358.a (2 * 374) :=
  a_pos_of (p := 743) (q := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_375 : 0 < OMA.S_oeis_a061358.a (2 * 375) :=
  a_pos_of (p := 743) (q := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_376 : 0 < OMA.S_oeis_a061358.a (2 * 376) :=
  a_pos_of (p := 739) (q := 13) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_377 : 0 < OMA.S_oeis_a061358.a (2 * 377) :=
  a_pos_of (p := 751) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_378 : 0 < OMA.S_oeis_a061358.a (2 * 378) :=
  a_pos_of (p := 751) (q := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_379 : 0 < OMA.S_oeis_a061358.a (2 * 379) :=
  a_pos_of (p := 751) (q := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_380 : 0 < OMA.S_oeis_a061358.a (2 * 380) :=
  a_pos_of (p := 757) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_381 : 0 < OMA.S_oeis_a061358.a (2 * 381) :=
  a_pos_of (p := 757) (q := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_382 : 0 < OMA.S_oeis_a061358.a (2 * 382) :=
  a_pos_of (p := 761) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_383 : 0 < OMA.S_oeis_a061358.a (2 * 383) :=
  a_pos_of (p := 761) (q := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_384 : 0 < OMA.S_oeis_a061358.a (2 * 384) :=
  a_pos_of (p := 761) (q := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_385 : 0 < OMA.S_oeis_a061358.a (2 * 385) :=
  a_pos_of (p := 757) (q := 13) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_386 : 0 < OMA.S_oeis_a061358.a (2 * 386) :=
  a_pos_of (p := 769) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_387 : 0 < OMA.S_oeis_a061358.a (2 * 387) :=
  a_pos_of (p := 769) (q := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_388 : 0 < OMA.S_oeis_a061358.a (2 * 388) :=
  a_pos_of (p := 773) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_389 : 0 < OMA.S_oeis_a061358.a (2 * 389) :=
  a_pos_of (p := 773) (q := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_390 : 0 < OMA.S_oeis_a061358.a (2 * 390) :=
  a_pos_of (p := 773) (q := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_391 : 0 < OMA.S_oeis_a061358.a (2 * 391) :=
  a_pos_of (p := 769) (q := 13) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_392 : 0 < OMA.S_oeis_a061358.a (2 * 392) :=
  a_pos_of (p := 773) (q := 11) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_393 : 0 < OMA.S_oeis_a061358.a (2 * 393) :=
  a_pos_of (p := 773) (q := 13) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_394 : 0 < OMA.S_oeis_a061358.a (2 * 394) :=
  a_pos_of (p := 769) (q := 19) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_395 : 0 < OMA.S_oeis_a061358.a (2 * 395) :=
  a_pos_of (p := 787) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_396 : 0 < OMA.S_oeis_a061358.a (2 * 396) :=
  a_pos_of (p := 787) (q := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_397 : 0 < OMA.S_oeis_a061358.a (2 * 397) :=
  a_pos_of (p := 787) (q := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_398 : 0 < OMA.S_oeis_a061358.a (2 * 398) :=
  a_pos_of (p := 773) (q := 23) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_399 : 0 < OMA.S_oeis_a061358.a (2 * 399) :=
  a_pos_of (p := 787) (q := 11) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_400 : 0 < OMA.S_oeis_a061358.a (2 * 400) :=
  a_pos_of (p := 797) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_401 : 0 < OMA.S_oeis_a061358.a (2 * 401) :=
  a_pos_of (p := 797) (q := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_402 : 0 < OMA.S_oeis_a061358.a (2 * 402) :=
  a_pos_of (p := 797) (q := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_403 : 0 < OMA.S_oeis_a061358.a (2 * 403) :=
  a_pos_of (p := 787) (q := 19) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_404 : 0 < OMA.S_oeis_a061358.a (2 * 404) :=
  a_pos_of (p := 797) (q := 11) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_405 : 0 < OMA.S_oeis_a061358.a (2 * 405) :=
  a_pos_of (p := 797) (q := 13) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_406 : 0 < OMA.S_oeis_a061358.a (2 * 406) :=
  a_pos_of (p := 809) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_407 : 0 < OMA.S_oeis_a061358.a (2 * 407) :=
  a_pos_of (p := 811) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_408 : 0 < OMA.S_oeis_a061358.a (2 * 408) :=
  a_pos_of (p := 811) (q := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_409 : 0 < OMA.S_oeis_a061358.a (2 * 409) :=
  a_pos_of (p := 811) (q := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_410 : 0 < OMA.S_oeis_a061358.a (2 * 410) :=
  a_pos_of (p := 809) (q := 11) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_411 : 0 < OMA.S_oeis_a061358.a (2 * 411) :=
  a_pos_of (p := 811) (q := 11) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_412 : 0 < OMA.S_oeis_a061358.a (2 * 412) :=
  a_pos_of (p := 821) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_413 : 0 < OMA.S_oeis_a061358.a (2 * 413) :=
  a_pos_of (p := 823) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_414 : 0 < OMA.S_oeis_a061358.a (2 * 414) :=
  a_pos_of (p := 823) (q := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_415 : 0 < OMA.S_oeis_a061358.a (2 * 415) :=
  a_pos_of (p := 827) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_416 : 0 < OMA.S_oeis_a061358.a (2 * 416) :=
  a_pos_of (p := 829) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_417 : 0 < OMA.S_oeis_a061358.a (2 * 417) :=
  a_pos_of (p := 829) (q := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_418 : 0 < OMA.S_oeis_a061358.a (2 * 418) :=
  a_pos_of (p := 829) (q := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_419 : 0 < OMA.S_oeis_a061358.a (2 * 419) :=
  a_pos_of (p := 827) (q := 11) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_420 : 0 < OMA.S_oeis_a061358.a (2 * 420) :=
  a_pos_of (p := 829) (q := 11) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_421 : 0 < OMA.S_oeis_a061358.a (2 * 421) :=
  a_pos_of (p := 839) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_422 : 0 < OMA.S_oeis_a061358.a (2 * 422) :=
  a_pos_of (p := 839) (q := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_423 : 0 < OMA.S_oeis_a061358.a (2 * 423) :=
  a_pos_of (p := 839) (q := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_424 : 0 < OMA.S_oeis_a061358.a (2 * 424) :=
  a_pos_of (p := 829) (q := 19) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_425 : 0 < OMA.S_oeis_a061358.a (2 * 425) :=
  a_pos_of (p := 839) (q := 11) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_426 : 0 < OMA.S_oeis_a061358.a (2 * 426) :=
  a_pos_of (p := 839) (q := 13) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_427 : 0 < OMA.S_oeis_a061358.a (2 * 427) :=
  a_pos_of (p := 823) (q := 31) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_428 : 0 < OMA.S_oeis_a061358.a (2 * 428) :=
  a_pos_of (p := 853) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_429 : 0 < OMA.S_oeis_a061358.a (2 * 429) :=
  a_pos_of (p := 853) (q := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_430 : 0 < OMA.S_oeis_a061358.a (2 * 430) :=
  a_pos_of (p := 857) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_431 : 0 < OMA.S_oeis_a061358.a (2 * 431) :=
  a_pos_of (p := 859) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_432 : 0 < OMA.S_oeis_a061358.a (2 * 432) :=
  a_pos_of (p := 859) (q := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_433 : 0 < OMA.S_oeis_a061358.a (2 * 433) :=
  a_pos_of (p := 863) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_434 : 0 < OMA.S_oeis_a061358.a (2 * 434) :=
  a_pos_of (p := 863) (q := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_435 : 0 < OMA.S_oeis_a061358.a (2 * 435) :=
  a_pos_of (p := 863) (q := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_436 : 0 < OMA.S_oeis_a061358.a (2 * 436) :=
  a_pos_of (p := 859) (q := 13) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_437 : 0 < OMA.S_oeis_a061358.a (2 * 437) :=
  a_pos_of (p := 863) (q := 11) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_438 : 0 < OMA.S_oeis_a061358.a (2 * 438) :=
  a_pos_of (p := 863) (q := 13) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_439 : 0 < OMA.S_oeis_a061358.a (2 * 439) :=
  a_pos_of (p := 859) (q := 19) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_440 : 0 < OMA.S_oeis_a061358.a (2 * 440) :=
  a_pos_of (p := 877) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_441 : 0 < OMA.S_oeis_a061358.a (2 * 441) :=
  a_pos_of (p := 877) (q := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_442 : 0 < OMA.S_oeis_a061358.a (2 * 442) :=
  a_pos_of (p := 881) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_443 : 0 < OMA.S_oeis_a061358.a (2 * 443) :=
  a_pos_of (p := 883) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_444 : 0 < OMA.S_oeis_a061358.a (2 * 444) :=
  a_pos_of (p := 883) (q := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_445 : 0 < OMA.S_oeis_a061358.a (2 * 445) :=
  a_pos_of (p := 887) (q := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_446 : 0 < OMA.S_oeis_a061358.a (2 * 446) :=
  a_pos_of (p := 887) (q := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_447 : 0 < OMA.S_oeis_a061358.a (2 * 447) :=
  a_pos_of (p := 887) (q := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_448 : 0 < OMA.S_oeis_a061358.a (2 * 448) :=
  a_pos_of (p := 883) (q := 13) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_449 : 0 < OMA.S_oeis_a061358.a (2 * 449) :=
  a_pos_of (p := 887) (q := 11) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_450 : 0 < OMA.S_oeis_a061358.a (2 * 450) :=
  a_pos_of (p := 887) (q := 13) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
private theorem exists_block_301_320 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 320) :
    0 < OMA.S_oeis_a061358.a (2 * n) := by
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
    0 < OMA.S_oeis_a061358.a (2 * n) := by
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
    0 < OMA.S_oeis_a061358.a (2 * n) := by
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
    0 < OMA.S_oeis_a061358.a (2 * n) := by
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
    0 < OMA.S_oeis_a061358.a (2 * n) := by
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
    0 < OMA.S_oeis_a061358.a (2 * n) := by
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
    0 < OMA.S_oeis_a061358.a (2 * n) := by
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
    0 < OMA.S_oeis_a061358.a (2 * n) := by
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
    0 < OMA.S_oeis_a061358.a (2 * n) := by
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
  ∀ n : ℕ, 300 < n → n ≤ 450 → 0 < OMA.S_oeis_a061358.a (2 * n)

def H2 : Prop :=
  ∀ n : ℕ, 450 < n → 0 < OMA.S_oeis_a061358.a (2 * n)

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a061358_R1.H2 := by
  intro h1 h2 n hn _
  rcases Nat.lt_or_ge 450 n with h | h
  · exact h2 n h
  · exact h1 n hn h

end OMA.R_oeis_a061358_R1_H2_R1
